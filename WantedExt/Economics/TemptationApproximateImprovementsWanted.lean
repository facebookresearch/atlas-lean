/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace WantedExt.Economics.TemptationApproximateImprovementsWanted

def lotterySimplex (B : Type*) [Fintype B] : Set (B → ℝ) :=
  {p | (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1}

def isMenu (B : Type*) [Fintype B] (x : Set (B → ℝ)) : Prop :=
  x.Nonempty ∧ IsClosed x ∧ x ⊆ lotterySimplex B

def strictPref {α : Type*} (R : α → α → Prop) (x y : α) : Prop :=
  R x y ∧ ¬ R y x

def isExpectedUtility (B : Type*) [Fintype B] (U : (B → ℝ) → ℝ) : Prop :=
  ∃ f : B → ℝ, ∀ β ∈ lotterySimplex B, U β = ∑ b, β b * f b

def bestCommitments (B : Type*) [Fintype B]
    (R : Set (B → ℝ) → Set (B → ℝ) → Prop) (x : Set (B → ℝ)) : Set (B → ℝ) :=
  {α | α ∈ x ∧ ∀ α' ∈ x, R {α} {α'}}

def isApproxImprovement (B : Type*) [Fintype B]
    (R : Set (B → ℝ) → Set (B → ℝ) → Prop) (x : Set (B → ℝ)) (β : B → ℝ) : Prop :=
  isMenu B x ∧ β ∈ lotterySimplex B ∧
    β ∈ closure {β' | β' ∈ lotterySimplex B ∧ strictPref R (x ∪ {β'}) x}

def satisfiesAIC (B : Type*) [Fintype B]
    (R : Set (B → ℝ) → Set (B → ℝ) → Prop) : Prop :=
  ∀ (x : Set (B → ℝ)) (β : B → ℝ), isApproxImprovement B R x β →
    ∀ (x' : Set (B → ℝ)) (_ : isMenu B x') (_ : x' ⊆ x)
      (α : B → ℝ) (_ : α ∈ bestCommitments B R x'),
      strictPref R {α} {β} → strictPref R {α} (x' ∪ {β})

noncomputable def temptationCost (B : Type*) [Fintype B] (m : ℕ)
    (v : Fin m → (B → ℝ) → ℝ) (x : Set (B → ℝ)) (β : B → ℝ) : ℝ :=
  (∑ j, sSup (v j '' x)) - ∑ j, v j β

noncomputable def temptationValue (B : Type*) [Fintype B] (I : ℕ)
    (q : Fin I → ℝ) (m : Fin I → ℕ) (u : (B → ℝ) → ℝ)
    (v : ∀ i, Fin (m i) → (B → ℝ) → ℝ) (x : Set (B → ℝ)) : ℝ :=
  ∑ i, q i * sSup ((fun β => u β - temptationCost B (m i) (v i) x β) '' x)

def hasTemptationRepresentation (B : Type*) [Fintype B]
    (R : Set (B → ℝ) → Set (B → ℝ) → Prop) : Prop :=
  ∃ (I : ℕ) (q : Fin I → ℝ) (m : Fin I → ℕ) (u : (B → ℝ) → ℝ)
    (v : ∀ i, Fin (m i) → (B → ℝ) → ℝ),
    (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
    isExpectedUtility B u ∧ (∀ i j, isExpectedUtility B (v i j)) ∧
    ∀ x y : Set (B → ℝ), isMenu B x → isMenu B y →
      (R x y ↔ temptationValue B I q m u v y ≤ temptationValue B I q m u v x)

/-- **Temptation representations satisfy approximate improvements are chosen.**
Let `B` be a finite nonempty set of prizes, `lotterySimplex B` the set `Δ(B)` of
lotteries on `B`, and `R` a preference on menus (nonempty closed subsets of
`Δ(B)`, `isMenu`). A function is an expected-utility function
(`isExpectedUtility`) when it is the expectation of a Bernoulli utility on
`Δ(B)`. The best commitments (`bestCommitments`) in a menu `x` are the lotteries
in `x` whose singletons weakly dominate every singleton from `x`. A lottery is
an approximate improvement (`isApproxImprovement`) for a menu `x` when it lies
in the closure of the lotteries whose addition to `x` is a strict improvement.
The preference satisfies approximate improvements are chosen (`satisfiesAIC`)
when, for every such `β` and `x`, every submenu `x'` and every best commitment
`α` of `x'` strictly preferred to `β` alone is also strictly preferred to `x'`
with `β` added. `R` has a temptation representation
(`hasTemptationRepresentation`) when some `V_T` (`temptationValue`, with costs
`temptationCost`) of the source's form, with positive weights summing to one
and expected-utility `u` and `v`, represents `R` on menus. Each finite index set
`Jᵢ` of the source is `Fin (m i)`; maxima over menus are formalized as `sSup` of
the values on the menu (on the compact menus with continuous expected-utility
functions, these suprema are the maxima of the source).

Source: E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven
preferences", _Review of Economic Studies_ 76 (2009), 937–971,
https://doi.org/10.1111/j.1467-937X.2009.00560.x, Appendix E, Lemma 7 and its
proof (pp. 964–965). -/
theorem_wanted temptationRepresentation_approxImprovementsChosen
    (B : Type*) [Fintype B] [Nonempty B]
    (R : Set (B → ℝ) → Set (B → ℝ) → Prop) :
    hasTemptationRepresentation B R → satisfiesAIC B R

end WantedExt.Economics.TemptationApproximateImprovementsWanted
