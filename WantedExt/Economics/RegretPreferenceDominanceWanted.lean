/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.Compact
public import WantedExt.Economics.MenuSupportFunctionsWanted

@[expose] public section

open MeasureTheory

namespace WantedExt.Economics.RegretPreferenceDominance

open MathlibExt.Economics.MenuSupportFunctionsWanted

abbrev utilSpace (Z : Type*) [Fintype Z] :=
  { u : Z → ℝ // ∑ z, u z = 0 ∧ ∑ z, u z ^ 2 = 1 }

noncomputable def evalUtil (Z : Type*) [Fintype Z] (u : Z → ℝ) (p : Z → ℝ) : ℝ :=
  ∑ z, u z * p z

noncomputable def maxUtil (Z : Type*) [Fintype Z] (A : Set (Z → ℝ)) (u : Z → ℝ) : ℝ :=
  sSup ((fun p => evalUtil Z u p) '' A)

def IsMenu (Z : Type*) [Fintype Z] (A : Set (Z → ℝ)) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ A ⊆ lotterySimplex Z

noncomputable def regretV (Z : Type*) [Fintype Z] (μ : Measure (utilSpace Z))
    (K : ℝ) (A : Set (Z → ℝ)) : ℝ :=
  sSup ((fun p => ∫ u, (evalUtil Z (u : utilSpace Z).val p -
      K * (maxUtil Z A (u : utilSpace Z).val - evalUtil Z (u : utilSpace Z).val p)) ∂μ) '' A)

noncomputable def regretExpUtil (Z : Type*) [Fintype Z] (μ : Measure (utilSpace Z))
    (p : Z → ℝ) : ℝ :=
  ∫ u, evalUtil Z (u : utilSpace Z).val p ∂μ

noncomputable def regretCost (Z : Type*) [Fintype Z] (μ : Measure (utilSpace Z))
    (K : ℝ) (A : Set (Z → ℝ)) : ℝ :=
  sInf ((fun p => ∫ u, K * (maxUtil Z A (u : utilSpace Z).val -
    evalUtil Z (u : utilSpace Z).val p) ∂μ) '' A)

noncomputable def regretNorm (Z : Type*) [Fintype Z] (μ : Measure (utilSpace Z)) : ℝ :=
  Real.sqrt (∑ z, (∫ u, (u : utilSpace Z).val z ∂μ) ^ 2)

def IsRegretRepresentation (Z : Type*) [Fintype Z] (μ : Measure (utilSpace Z))
    [IsProbabilityMeasure μ] (K : ℝ) (V : Set (Z → ℝ) → ℝ) : Prop :=
  0 ≤ K ∧ ∀ A, IsMenu Z A → V A = regretV Z μ K A

def IsRegretPreference (Z : Type*) [Fintype Z]
    (R : Set (Z → ℝ) → Set (Z → ℝ) → Prop) : Prop :=
  ∃ (μ : Measure (utilSpace Z)) (_ : IsProbabilityMeasure μ) (K : ℝ) (V : Set (Z → ℝ) → ℝ),
    IsRegretRepresentation Z μ K V ∧
    ∀ A B, IsMenu Z A → IsMenu Z B → (R A B ↔ V B ≤ V A)

def SatisfiesDominance (Z : Type*) [Fintype Z]
    (R : Set (Z → ℝ) → Set (Z → ℝ) → Prop) : Prop :=
  ∀ (p q : Z → ℝ) (A : Set (Z → ℝ)),
    p ∈ lotterySimplex Z → q ∈ lotterySimplex Z → IsMenu Z A → p ∈ A →
    R {p} {q} → R A (A ∪ {q})

/-- **Regret preferences satisfy dominance.** Let `Z` be a finite set of prizes,
`lotterySimplex Z` the probability simplex `Δ(Z)`, and menus the nonempty closed
subsets of `Δ(Z)` (`IsMenu`). Let `utilSpace Z` be the set
`U = {u : ∑ u = 0 ∧ ∑ u ^ 2 = 1}` of normalized zero-mean utilities, with `μ`
a Borel probability measure on `U` (the `BorelSpace` instance on the subtype)
and `K ≥ 0`. Expected utility `u(p)` is the dot product `∑ z, u z * p z`
(`evalUtil`), and the maxima and minima over menus are formalized as `sSup` and
`sInf` (`maxUtil`, `regretV`, `regretCost`). A regret representation
(`IsRegretRepresentation`) is `μ`, `K` and `V` with
`V(A) = max_{p ∈ A} ∫ [u(p) - K (max_{q ∈ A} u(q) - u(p))] μ(du)` on every menu;
it represents `R` when `R A B ↔ V B ≤ V A` for all menus `A B`. A regret
preference (`IsRegretPreference`) is one with a regret representation. The
rearranged representation uses `v(p) = ∫ u(p) μ(du)` (`regretExpUtil`),
`r(A) = min_{p ∈ A} ∫ K (max_{q ∈ A} u(q) - u(p)) μ(du)` (`regretCost`), and
`‖v‖` (`regretNorm`), the Euclidean norm of the mean-utility vector with
coordinates `∫ u_z μ(du)`. Dominance (`SatisfiesDominance`) says that for
`p q ∈ Δ(Z)` and a menu `A` with `p ∈ A`, `{p} ≿ {q}` implies `A ≿ A ∪ {q}`.
Every regret preference satisfies dominance.

Source: T. Sarver, "Anticipating regret: why fewer options may be better",
_Econometrica_ 76(2) (2008), 263–305,
https://doi.org/10.1111/j.1468-0262.2008.00834.x, Section 3.1, Lemma 2 and its
proof (equation (4) is the rearranged representation used). -/
theorem_wanted regretPreference_satisfiesDominance (Z : Type*) [Fintype Z]
    (R : Set (Z → ℝ) → Set (Z → ℝ) → Prop) :
    IsRegretPreference Z R → SatisfiesDominance Z R

end WantedExt.Economics.RegretPreferenceDominance
