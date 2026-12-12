/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Basic
public import Mathlib.GroupTheory.Finiteness

/-!
# The language of functional equations

Sections 4 and 5 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling
conjecture*, Ann. of Math. 200 (2024). A functional equation on `α : G → H` asserts that the
translates `α (x + h j) + E j` partition `H` for every `x`. A property of functions `G → H` is
*expressible* if it is the set of solutions of finitely many functional equations, and *weakly
expressible* if it is the projection of an expressible property of pairs `(α, β)` with `β`
valued in an auxiliary finite group. Theorem 4.1 turns an aperiodic weakly expressible property
into an aperiodic system of tiling equations; we also record the closure properties of
Lemma 4.22 and the basic library of Section 5.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture

/-- A functional equation `⊎_{j < J} (α (x + shift j) + E j) = H`, given by its shifts and
sets. -/
structure FunEq (G H : Type*) where
  /-- The number of terms. -/
  J : ℕ
  /-- The shift of each term. -/
  shift : Fin J → G
  /-- The set of each term. -/
  E : Fin J → Set H

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- `α` solves the functional equation `e`: for every `x`, the sets `α (x + e.shift j) + e.E j`
partition `H`, that is, every `y ∈ H` lies in exactly one of them. -/
def FunEq.Holds (e : FunEq G H) (α : G → H) : Prop :=
  ∀ x : G, ∀ y : H, ∃! j : Fin e.J, y - α (x + e.shift j) ∈ e.E j

/-- A property of functions `G → H` is expressible if it is equivalent to a finite system of
functional equations. -/
def Expressible (P : (G → H) → Prop) : Prop :=
  ∃ S : List (FunEq G H), ∀ α, P α ↔ ∀ e ∈ S, e.Holds α

/-- A property of functions `G → H` is weakly expressible if, for some finite abelian group `K`,
it is the existential projection of an expressible property of functions `G → H × K`. -/
def WeaklyExpressible (P : (G → H) → Prop) : Prop :=
  ∃ (K : Type) (_ : AddCommGroup K) (_ : Finite K) (Q : (G → H × K) → Prop),
    Expressible Q ∧ ∀ α, P α ↔ ∃ β : G → K, Q (fun x => (α x, β x))

/-- A function `α : G → H` is periodic if it is invariant under a subgroup of finite index. -/
def IsPeriodicFun (α : G → H) : Prop :=
  ∃ Λ : AddSubgroup G, Λ.FiniteIndex ∧ ∀ x, ∀ h ∈ Λ, α (x + h) = α x

/-- A property is aperiodic if some function has it and every function with it is
non-periodic. -/
def IsAperiodicProperty (P : (G → H) → Prop) : Prop :=
  (∃ α, P α) ∧ ∀ α, P α → ¬ IsPeriodicFun α

/-! ### Closure properties (Lemma 4.22) -/

theorem Expressible.weaklyExpressible {P : (G → H) → Prop} (hP : Expressible P) :
    WeaklyExpressible P := by
  sorry

theorem Expressible.and {P Q : (G → H) → Prop} (hP : Expressible P) (hQ : Expressible Q) :
    Expressible (fun α => P α ∧ Q α) := by
  sorry

theorem WeaklyExpressible.and {P Q : (G → H) → Prop} (hP : WeaklyExpressible P)
    (hQ : WeaklyExpressible Q) : WeaklyExpressible (fun α => P α ∧ Q α) := by
  sorry

theorem WeaklyExpressible.congr {P Q : (G → H) → Prop} (hP : WeaklyExpressible P)
    (h : ∀ α, P α ↔ Q α) : WeaklyExpressible Q := by
  sorry

/-- A single functional equation is expressible. -/
theorem FunEq.expressible (e : FunEq G H) : Expressible e.Holds := by
  sorry

/-- The property that always holds is expressible. -/
theorem expressible_true : Expressible (fun _ : G → H => True) := by
  sorry

/-- **Lift and reindexing** (Lemma 4.22(i)): composing with a surjective homomorphism
`φ : H →+ H₁` preserves weak expressibility. -/
theorem WeaklyExpressible.comp_surjective {H₁ : Type*} [AddCommGroup H₁] {P : (G → H₁) → Prop}
    (hP : WeaklyExpressible P) (φ : H →+ H₁) (hφ : Function.Surjective φ) :
    WeaklyExpressible (fun α : G → H => P (fun x => φ (α x))) := by
  sorry

/-- **Existential quantification** (Lemma 4.22(iv)). -/
theorem WeaklyExpressible.exists_snd {K : Type} [AddCommGroup K] [Finite K]
    {P : (G → H × K) → Prop} (hP : WeaklyExpressible P) :
    WeaklyExpressible (fun α : G → H => ∃ β : G → K, P (fun x => (α x, β x))) := by
  sorry

/-- **Pullback** (Lemma 4.22(ii)): a property of functions on `G'` holding at every base point
along a homomorphism `ι : G' →+ G`. -/
theorem WeaklyExpressible.pullback {G' : Type*} [AddCommGroup G'] {P : (G' → H) → Prop}
    (hP : WeaklyExpressible P) (ι : G' →+ G) :
    WeaklyExpressible (fun α : G → H => ∀ x₀ : G, P (fun x' => α (x₀ + ι x'))) := by
  sorry

/-! ### A library of expressible properties (Section 5) -/

/-- **Constancy modulo a subgroup** (Proposition 5.3): for finitely generated `G`, taking values
in a single coset of `H'` is expressible. -/
theorem expressible_mem_coset [AddGroup.FG G] (H' : AddSubgroup H) :
    Expressible (fun α : G → H => ∃ c : H, ∀ x, α x - c ∈ H') := by
  sorry

/-- **Periodicity along a vector** (a case of Corollary 5.4). -/
theorem expressible_periodic (v : G) : Expressible (fun α : G → H => ∀ x, α (x + v) = α x) := by
  sorry

/-- **Linear constraints up to a constant** (Corollary 5.5, in homomorphism form): for finitely
generated `G` and a homomorphism `φ : H →+ C`, constancy of `φ ∘ α` is expressible. -/
theorem expressible_const_comp [AddGroup.FG G] {C : Type*} [AddCommGroup C] (φ : H →+ C) :
    Expressible (fun α : G → H => ∃ c : C, ∀ x, φ (α x) = c) := by
  sorry

/-! ### From functional equations to tilings (Theorem 4.1) -/

/-- **Converting an aperiodic weakly expressible property into an aperiodic system of tiling
equations** (Theorem 4.1 with the reduction of Theorem 4.16 to Theorem 3.4). -/
theorem exists_aperiodicTilingSystem_of_weaklyExpressible {G H : Type} [AddCommGroup G]
    [AddCommGroup H] [Finite H] {P : (G → H) → Prop} (hP : WeaklyExpressible P)
    (hap : IsAperiodicProperty P) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Finite K) (M : ℕ) (F : Fin M → Set (G × K)),
      0 < M ∧ (∀ i, (F i).Finite) ∧ (∀ i, (F i).Nonempty) ∧ IsAperiodicTilingSystem F := by
  sorry

end MathlibExt.Combinatorics.PeriodicTiling
