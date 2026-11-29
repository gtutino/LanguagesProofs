open import nb_lang

-- We want to prove Prop = ∀ t,t' ∈ T, ∀ A ∈ Type : (t ▷ A ∧ t ╌> t' ⟶  t' ▷ A)

-- Here we prove by rule induction on the relation t ▷ A
-- Φ(t,A) = (∀ t' ∈ T : t ╌> t' ⟶  t' ▷ A)
-- We show that ∀ t ∈ T, ∀ A ∈ Type : t ▷ A ⟶  Φ(t,A)
theorem-ri : {t : T} → {A : Type} → t ▷ A → (t' : T) → t ╌> t' → t' ▷ A

theorem-ri (T-succ t t-nat) t' (S-succ _ t'' singlestep) =
        T-succ      -- succ t'' ▷ Nat
        t''
        (theorem-ri -- t'' ▷ Nat
        t-nat       -- t ▷ Nat
        t''
        singlestep) -- t ╌> t''

theorem-ri (T-pred t t-nat) t' S-pred-zero = T-zero

theorem-ri (T-pred t (T-succ _ t-nat)) t' (S-pred-succ _ _) = t-nat

theorem-ri (T-pred t t-nat) t' (S-pred _ t'' singlestep) =
        T-pred      -- pred t'' ▷ Nat
        t''
        (theorem-ri
        t-nat       -- t ▷ Nat
        t''
        singlestep) -- t ╌> t''

theorem-ri (T-isz t t-type) t' S-isz-zero = T-tt

theorem-ri (T-isz t t-type) t' (S-isz-succ _ _) = T-ff

theorem-ri (T-isz t t-nat) t' (S-isz _ t'' singlestep) =
        T-isz       -- isz t'' ▷ Nat
        t''
        (theorem-ri -- t'' ▷ Nat
        t-nat       -- t ▷ Nat
        t''
        singlestep) -- t ╌> t''


theorem-ri (T-ite t1 t2 t3 A t1-bool t2-A t3-A) t' (S-ite-tt _ _) = t2-A

theorem-ri (T-ite t1 t2 t3 A t1-bool t2-A t3-A) t' (S-ite-ff _ _) = t3-A

theorem-ri (T-ite t1 t2 t3 A t1-bool t2-A t3-A) t' (S-ite _ _ _ t1' singlestep) =
        T-ite
        t1' t2 t3
        A
        (theorem-ri -- t1' ▷ Bool
        t1-bool     -- t1 ▷ Bool
        t1'
        singlestep) -- t1 ╌> t1'
        t2-A
        t3-A

-- Here we prove by structural induction on the term t : T
-- Φ(t) = (∀ t' ∈ T, ∀ A ∈ Type : t ▷ A ∧ t ╌> t' ⟶  t' ▷ A)
-- We show that ∀ t ∈ T : Φ(t)
theorem-si : (t : T) → (t' : T) → (A : Type) → t ▷ A → t ╌> t' → t' ▷ A

theorem-si (succ t) t' A (T-succ _ t-nat) (S-succ _ t'' singlestep) =
        T-succ      -- succ t'' ▷ Nat
        t''
        (theorem-si -- t'' ▷ Nat
        t t''
        A
        t-nat       -- t ▷ Nat
        singlestep) -- t ╌> t''

theorem-si (pred t) t' A (T-pred zero zero-nat) S-pred-zero = zero-nat

theorem-si (pred t) t' A (T-pred _ (T-succ _ t-type)) (S-pred-succ _ _) = t-type

theorem-si (pred t) t' A (T-pred _ t-nat) (S-pred _ t'' singlestep) =
        T-pred      -- pred t'' ▷ Nat
        t''
        (theorem-si -- t'' ▷ Nat
        t t''
        A
        t-nat       -- t ▷ Nat
        singlestep) -- t ╌> t''

theorem-si (isz t) t' A (T-isz _ t-type) S-isz-zero = T-tt

theorem-si (isz t) t' A (T-isz _ t-type) (S-isz-succ _ _) = T-ff

theorem-si (isz t) t' A (T-isz _ t-nat) (S-isz _ t'' singlestep) =
        T-isz       -- isz t'' ▷ Nat
        t''
        (theorem-si -- t'' ▷ Nat
        t t''
        Nat
        t-nat       -- t ▷ Nat
        singlestep) -- t ╌> t''

theorem-si (ite t1 t2 t3) _ A (T-ite _ _ _ _ _ t2-A _) (S-ite-tt _ _) = t2-A

theorem-si (ite t1 t2 t3) _ A (T-ite _ _ _ _ _ _ t3-A) (S-ite-ff _ _) = t3-A

theorem-si (ite t1 t2 t3) t' A (T-ite _ _ _ _ t1-bool t2-A t3-A) (S-ite _ _ _ t1' singlestep) =
        T-ite
        t1' t2 t3
        A
        (theorem-si -- t1' ▷ Bool
        t1 t1'
        Bool
        t1-bool     -- t ▷ Bool
        singlestep) -- t1 ╌> t1'
        t2-A        -- t2 ▷ A
        t3-A        -- t3 ▷ A
