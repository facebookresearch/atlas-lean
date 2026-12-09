/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import WantedExt.TheoryOfComputation.ConstraintSatisfactionWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.CSP

/-- An `n`-ary operation on the finite domain of `A`. -/
abbrev Operation (A : FinRelStruct) (n : ℕ) :=
  (Fin n → Fin A.2.1) → Fin A.2.1

/-- Coordinatewise preservation of an `m`-ary relation by an `n`-ary operation. -/
def Preserves (A : FinRelStruct) (n m : ℕ) (f : Operation A n)
    (S : Set (Fin m → Fin A.2.1)) : Prop :=
  ∀ t : Fin n → Fin m → Fin A.2.1,
    (∀ i, t i ∈ S) → (fun j => f (fun i => t i j)) ∈ S

/-- The interpretation of a basic relation of the template. -/
def basicRelation (A : FinRelStruct) (s : Fin A.1.length) :
    Set (Fin (A.1.getD s.val 0) → Fin A.2.1) :=
  { t | List.ofFn (fun j => (t j).val) ∈ A.2.2.getD s.val [] }

/-- A polymorphism is a positive-arity operation preserving every basic relation. -/
def IsPolymorphism (A : FinRelStruct) (n : ℕ) (f : Operation A n) : Prop :=
  0 < n ∧ ∀ s : Fin A.1.length,
    Preserves A n (A.1.getD s.val 0) f (basicRelation A s)

/-- The arity-indexed family `Pol(A)` of all positive-arity polymorphisms. -/
def Pol (A : FinRelStruct) (n : ℕ) : Set (Operation A n) :=
  { f | IsPolymorphism A n f }

/-- Identification of the domain of the categorical power with a finite interval. -/
noncomputable def powerEquiv (A : FinRelStruct) (n : ℕ) :
    (Fin n → Fin A.2.1) ≃ Fin (A.2.1 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

open Classical in
/-- The categorical power: a tuple belongs to a relation exactly when each coordinate
belongs to that relation of `A`. Domain elements are encoded using `powerEquiv`. -/
noncomputable def categoricalPower (A : FinRelStruct) (n : ℕ) : FinRelStruct :=
  (A.1, A.2.1 ^ n, List.ofFn fun s : Fin A.1.length =>
    ((Finset.univ.filter fun t : Fin (A.1.getD s.val 0) → Fin (A.2.1 ^ n) =>
      ∀ i : Fin n, (fun j => (powerEquiv A n).symm (t j) i) ∈ basicRelation A s).toList.map
        fun t => List.ofFn (fun j => (t j).val)))

/-- The map from the encoded power domain induced by an operation, extended by zero
outside the domain to match `IsHom`'s natural-number interface. -/
noncomputable def powerMap (A : FinRelStruct) (n : ℕ) (f : Operation A n) : ℕ → ℕ :=
  fun x => if h : x < A.2.1 ^ n then (f ((powerEquiv A n).symm ⟨x, h⟩)).val else 0

/-- The domain map of a unary operation, extended by zero outside the domain. -/
def unaryMap (A : FinRelStruct) (f : Operation A 1) : ℕ → ℕ :=
  fun x => if h : x < A.2.1 then (f (fun _ => ⟨x, h⟩)).val else 0

/-- An operation is idempotent when it fixes every constant tuple. -/
def IsIdempotent (A : FinRelStruct) (n : ℕ) (f : Operation A n) : Prop :=
  ∀ x : Fin A.2.1, f (fun _ => x) = x

/-- Parameter-free relation and equality atoms in `k` variables; argument maps allow
repeated variables. -/
inductive PPAtom (A : FinRelStruct) (k : ℕ) where
  | rel (s : Fin A.1.length) (args : Fin (A.1.getD s.val 0) → Fin k)
  | equal (i j : Fin k)

/-- Satisfaction of an atomic formula by an assignment in the template domain. -/
def PPAtom.Realize (A : FinRelStruct) (k : ℕ) (v : Fin k → Fin A.2.1) :
    PPAtom A k → Prop
  | .rel s args => (fun j => v (args j)) ∈ basicRelation A s
  | .equal i j => v i = v j

/-- A relation is primitive-positive definable when an existentially quantified finite
conjunction of relation and equality atoms defines it, without named parameters. -/
def PPDefinable (A : FinRelStruct) (m : ℕ) (S : Set (Fin m → Fin A.2.1)) : Prop :=
  ∃ (k : ℕ) (ψ : List (PPAtom A (m + k))),
    ∀ x : Fin m → Fin A.2.1, x ∈ S ↔
      ∃ y : Fin k → Fin A.2.1, ∀ a ∈ ψ, PPAtom.Realize A (m + k) (Fin.append x y) a

/-- Polymorphisms of a finite nonempty relational template are precisely homomorphisms
from its categorical powers. They contain every projection, are closed under superposition
(hence form a clone), and preserve every primitive-positive definable relation. Unary
polymorphisms are exactly endomorphisms. Idempotence is the additional property
`IsIdempotent`, not a requirement on every polymorphism.

We use the standard positive-arity clone convention of Bulatov, Jeavons and Krokhin;
`TemplateWellFormed` supplies the finite signature, positive relation arities, and nonempty
finite domain. The domain size is arbitrary, not restricted to two elements.

Sources: Andrei Bulatov, Peter Jeavons and Andrei Krokhin, "Classifying the Complexity of
Constraints Using Finite Algebras", SIAM Journal on Computing 34(3) (2005); Dmitriy Zhuk,
"A Proof of the CSP Dichotomy Conjecture", FOCS (2017), Journal of the ACM (2020),
https://arxiv.org/abs/1704.01914. -/
public theorem_wanted polymorphisms_clone_wanted (A : FinRelStruct)
    (hA : TemplateWellFormed A) :
    (∀ (n : ℕ), 0 < n → ∀ f : Operation A n,
      f ∈ Pol A n ↔ IsHom (categoricalPower A n) A (powerMap A n f)) ∧
    (∀ (n : ℕ), 0 < n → ∀ i : Fin n, (fun x => x i) ∈ Pol A n) ∧
    (∀ (n m : ℕ), 0 < n → 0 < m → ∀ (f : Operation A n)
      (g : Fin n → Operation A m), f ∈ Pol A n → (∀ i, g i ∈ Pol A m) →
        (fun x => f (fun i => g i x)) ∈ Pol A m) ∧
    (∀ f : Operation A 1, f ∈ Pol A 1 ↔ IsHom A A (unaryMap A f)) ∧
    (∀ (n m : ℕ), 0 < n → ∀ (f : Operation A n) (S : Set (Fin m → Fin A.2.1)),
      f ∈ Pol A n → PPDefinable A m S → Preserves A n m f S)

end MetaMathlibExt.Complexity.CSP
