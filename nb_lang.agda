module nb_lang where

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

data Type : Set where
  Nat  : Type
  Bool : Type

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

-- Typing relation
data _▷_ : T → Type → Set where
  T-zero : zero ▷ Nat
  T-tt   : tt ▷ Bool
  T-ff   : ff ▷ Bool
  T-succ : (t : T) → t ▷ Nat → succ t ▷ Nat
  T-pred : (t : T) → t ▷ Nat → pred t ▷ Nat
  T-isz  : (t : T) → t ▷ Nat → isz t ▷ Bool
  T-ite  : (t1 t2 t3 : T) → (A : Type) → t1 ▷ Bool → t2 ▷ A → t3 ▷ A → ite t1 t2 t3 ▷ A
