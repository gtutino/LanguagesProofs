-- Syntax definition
data T : Set where
  tt   : T
  ff   : T
  zero : T
  succ : T → T
  pred : T → T
  isz  : T → T
  ite  : T → T → T → T

data Numeral : T → Set where
  N-zero : Numeral zero
  N-succ : {n : T} → Numeral n → Numeral (succ n)

data Boolean : T → Set where
  B-tt : Boolean tt
  B-ff : Boolean ff

data Value : T → Set where
  V-bool : {b : T} → Boolean b → Value b
  V-num  : {n : T} → Numeral n → Value n

-- Small-step operational semantics
data _╌>_ : T → T → Set where
  S-pred-zero : pred zero ╌> zero
  S-pred-succ : (n : T) → Numeral n → pred (succ n) ╌> n
  S-isz-zero  : isz zero ╌> tt
  S-isz-succ  : (n : T) → Numeral n → isz (succ n) ╌> ff
  S-ite-tt    : (t2 t3 : T) → ite tt t2 t3 ╌> t2
  S-ite-ff    : (t2 t3 : T) → ite ff t2 t3 ╌> t3
  S-succ      : (t t' : T) → (t ╌> t') → succ t ╌> succ t'
  S-pred      : (t t' : T) → (t ╌> t') → pred t ╌> pred t'
  S-isz       : (t t' : T) → (t ╌> t') → isz t ╌> isz t'
  S-ite       : (t1 t2 t3 t1' : T) → (t1 ╌> t1') → ite t1 t2 t3 ╌> ite t1' t2 t3

-- Multi-step operational semantics
data _╌>*_ : T → T → Set where
  M-refl : (t : T) → t ╌>* t
  M-step : (t1 t2 t3 : T) → t1 ╌> t2 → t2 ╌>* t3 → t1 ╌>* t3

-- Big-step operational semantics
data _⇓_ : T → T → Set where
  B-refl      : (v : T) → Value v → v ⇓ v
  B-succ      : (t n : T) → Numeral n → t ⇓ n → succ t ⇓ succ n
  B-pred-zero : (t : T) → t ⇓ zero → pred t ⇓ zero
  B-pred      : (t n : T) → Numeral n → t ⇓ succ n → pred t ⇓ n
  B-isz-tt    : (t : T) → t ⇓ zero → isz t ⇓ tt
  B-isz-ff    : (t n : T) → Numeral n → t ⇓ succ n → isz t ⇓ ff
  B-ite-tt    : (t1 t2 t3 v : T) → Value v → t1 ⇓ tt → t2 ⇓ v → ite t1 t2 t3 ⇓ v
  B-ite-ff    : (t1 t2 t3 v : T) → Value v → t1 ⇓ ff → t3 ⇓ v → ite t1 t2 t3 ⇓ v

-- Proofs
-- We want to prove Prop = ∀ t ∈ T, v ∈ V : t ⇓ v ⟷  t ╌>* v

-- (⟵ )
lemma1   : {t v : T} → t ╌>* v → Value v → t ⇓ v
lemma1-1 : {t s : T} → t ╌> s → (v : T) → Value v → s ⇓ v → t ⇓ v

lemma1 (M-refl t) v-val = B-refl t v-val
lemma1 {_} {v} (M-step t s u singlestep multistep) v-val =
        lemma1-1 singlestep v v-val
        (lemma1 multistep v-val) -- s ⇓ v

lemma1-1 S-pred-zero _ _ (B-refl _ _) =
        B-pred-zero zero             -- pred zero ⇓ zero
        (B-refl zero (V-num N-zero)) -- zero ⇓ zero

lemma1-1 (S-pred-succ n n-num) _ _ (B-refl _ n-val) =
        B-pred (succ n) n n-num             -- pred (succ n) ⇓ n
        (B-succ n n n-num (B-refl n n-val)) -- succ n ⇓ succ n

lemma1-1 (S-pred-succ n n-num) _ _ (B-succ t n1 n1-num hyp) =
        B-pred (succ n) (succ n1) (N-succ n1-num) -- pred (succ n) ⇓ (succ n1)
        (B-succ n (succ n1) (N-succ n1-num)
        (B-succ t n1 n1-num hyp))                 -- succ n ⇓ succ (succ n1)

lemma1-1 S-isz-zero _ _ (B-refl _ _) =
        B-isz-tt zero                -- isz zero ⇓ tt
        (B-refl zero (V-num N-zero)) -- zero ⇓ zero

lemma1-1 (S-isz-succ n n-num) _ _ (B-refl _ _) =
        B-isz-ff (succ n) n n-num -- isz (succ n) ⇓ ff
        (B-succ n n n-num         -- succ n ⇓ succ n
        (B-refl n (V-num n-num))) -- n ⇓ n

lemma1-1 (S-ite-tt t2 t3) v v-val hyp =
        B-ite-tt tt t2 t3 v v-val -- ite tt t2 t3 ⇓ v
        (B-refl tt (V-bool B-tt)) -- tt ⇓ tt
        hyp                       -- t2 ⇓ v

lemma1-1 (S-ite-ff t2 t3) v v-val hyp =
        B-ite-ff ff t2 t3 v v-val -- ite ff t2 t3 ⇓ v
        (B-refl ff (V-bool B-ff)) -- ff ⇓ ff
        hyp                       -- t3 ⇓ v

lemma1-1 (S-succ t t' singlestep) v (V-num (N-succ t'-num)) (B-refl _ _) =
        B-succ t t' t'-num          -- succ t ⇓ succ t'
        (lemma1-1                   -- t ⇓ t'
        singlestep                  -- t ╌> t'
        t'
        (V-num t'-num)              -- Val t'
        (B-refl t' (V-num t'-num))) -- t' ⇓ t'

lemma1-1 (S-succ t t' singlestep) _ _ (B-succ _ n n-num hyp) =
        B-succ t n n-num -- succ t ⇓ succ n
        (lemma1-1        -- t ⇓ n
        singlestep       -- t ╌> t'
        n
        (V-num n-num)    -- Num n
        hyp)             -- t' ⇓ n

-- (pred t) is not a value
lemma1-1 (S-pred t t' singlestep) _ _ (B-refl v (V-bool ()))
lemma1-1 (S-pred t t' singlestep) _ _ (B-refl v (V-num ()))

lemma1-1 (S-pred t t' singlestep) _ _ (B-pred-zero _ hyp) =
        B-pred-zero t  -- pred t ⇓ zero
        (lemma1-1      -- t ⇓ zero
        singlestep     -- t ╌> t'
        zero
        (V-num N-zero) -- Val zero
        hyp)           -- t' ⇓ zero

lemma1-1 (S-pred t t' singlestep) _ _ (B-pred _ n n-num hyp) =
        B-pred t n n-num       -- pred t ⇓ n
        (lemma1-1              -- t ⇓ succ n
        singlestep             -- t ╌> t'
        (succ n)
        (V-num (N-succ n-num)) -- Val succ n
        hyp)                   -- t' ⇓ succ n

-- (isz t) is not a value
lemma1-1 (S-isz t t' singlestep) _ _ (B-refl v (V-bool ()))
lemma1-1 (S-isz t t' singlestep) _ _ (B-refl v (V-num ()))

lemma1-1 (S-isz t t' singlestep) _ _ (B-isz-tt _ hyp) =
        B-isz-tt t     -- isz t ⇓ tt
        (lemma1-1      -- t ⇓ zero
        singlestep     -- t ╌> t'
        zero
        (V-num N-zero) -- Num zero
        hyp)           -- t' ⇓ zero

lemma1-1 (S-isz t t' singlestep) _ _ (B-isz-ff _ n n-num hyp) =
        B-isz-ff t n n-num     -- isz t ⇓ ff
        (lemma1-1              -- t ⇓ succ n
        singlestep             -- t ╌> t'
        (succ n)
        (V-num (N-succ n-num)) -- Num (succ n)
        hyp)                   -- t' ⇓ succ n

-- (ite t s u) is not a value
lemma1-1 (S-ite _ _ _ _ singlestep) _ _ (B-refl v (V-bool ()))
lemma1-1 (S-ite _ _ _ _ singlestep) _ _ (B-refl v (V-num ()))

lemma1-1 (S-ite t s u _ singlestep) _ _ (B-ite-tt t' _ _ v v-val hyp hyp2) =
        B-ite-tt t s u v v-val -- ite t s u ⇓ v
        (lemma1-1              -- t ⇓ tt
        singlestep             -- t ╌> t'
        tt
        (V-bool B-tt)          -- Val tt
        hyp)                   -- t' ⇓ tt
        hyp2                   -- s ⇓ v

lemma1-1 (S-ite t s u _ singlestep) _ _ (B-ite-ff t' _ _ v v-val hyp hyp2) =
        B-ite-ff t s u v v-val -- ite t s u ⇓ v
        (lemma1-1              -- t ⇓ ff
        singlestep             -- t ╌> t'
        ff
        (V-bool B-ff)          -- Val tt
        hyp)                   -- t' ⇓ tt
        hyp2                   -- u ⇓ v

-- (⟶ )
lemma2 : {t v : T} → t ⇓ v → Value v → t ╌>* v
lemma2 (B-refl v x) v-val = M-refl v
lemma2 (B-succ t n x eval) v-val = {!!}
lemma2 (B-pred-zero t eval) v-val = {!!}
lemma2 (B-pred t n x eval) v-val = {!!}
lemma2 (B-isz-tt t eval) v-val = {!!}
lemma2 (B-isz-ff t n x eval) v-val = {!!}
lemma2 (B-ite-tt t1 t2 t3 v x eval eval₁) v-val = {!!}
lemma2 (B-ite-ff t1 t2 t3 v x eval eval₁) v-val = {!!}
