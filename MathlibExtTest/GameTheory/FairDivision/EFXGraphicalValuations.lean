/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.EFXGraphicalValuations

/-! # Tests for EFX allocations with graphical valuations

* `additive`: additive valuations in which each agent values only the edges at it. They are
  graphical, so for every graph without loops or parallel edges a complete EFX allocation exists,
  and its EFX condition unfolds to the inequalities `v i (X j \ {g}) ≤ v i (X i)` through
  `partialEFXPredicate`.
* `triangle`: the triangle on three agents, whose three edges are the goods.
* Together, the two theorems give a graphical instance in which every complete EFX allocation gives
  some edge to an agent for which it is irrelevant, not an endpoint.
-/

namespace MathlibExtTest.GameTheory.FairDivision.EFXGraphicalValuations

open Finset
open scoped NNReal
open MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
open MathlibExt.GameTheory.FairDivision.EFXGraphicalValuations

variable {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]

/-- Additive valuations in which agent `i` values each edge `e` at it at `wt i e` and every other
edge at `0`. -/
noncomputable def additive (ends : γ → Sym2 ι) (wt : ι → γ → ℝ≥0) : ValuationProfile ι γ :=
  ⟨fun i S => ∑ e ∈ S.filter (fun e => i ∈ ends e), wt i e,
    fun i _ _ h => sum_le_sum_of_subset (filter_subset_filter _ h), fun i => by simp⟩

omit [Fintype ι] [Fintype γ] in
theorem additive_irrelevant (ends : γ → Sym2 ι) (wt : ι → γ → ℝ≥0) :
    ∀ i e S, i ∉ ends e → (additive ends wt).val i (insert e S) = (additive ends wt).val i S := by
  intro i e S hie
  simp only [additive, filter_insert, hie, ↓reduceIte]

-- Every graph without loops or parallel edges has a complete EFX allocation for additive
-- valuations of the edges at each agent, and its EFX condition unfolds to inequalities.
example (ends : γ → Sym2 ι) (hloop : ∀ e, ¬ (ends e).IsDiag) (hpar : Function.Injective ends)
    (wt : ι → γ → ℝ≥0) :
    ∃ X : PartialAllocation ι γ, IsComplete X ∧ ∀ i j, ∀ g ∈ X.val j,
      (additive ends wt).val i ((X.val j).erase g) ≤ (additive ends wt).val i (X.val i) := by
  obtain ⟨X, hX, hefx⟩ := exists_isComplete_efx_of_graphical ends hloop hpar (additive ends wt)
    (additive_irrelevant ends wt)
  exact ⟨X, hX, (partialEFXPredicate _ _).property.1 hefx⟩

/-- The triangle: edge `k` joins agents `k` and `k + 1`. -/
def triangle : Fin 3 → Sym2 (Fin 3) := fun k => s(k, k + 1)

theorem triangle_loopless : ∀ e, ¬ (triangle e).IsDiag := by decide

theorem triangle_injective : Function.Injective triangle := by decide

-- The triangle with any additive valuations of the edges at each agent has a complete EFX
-- allocation.
example (wt : Fin 3 → Fin 3 → ℝ≥0) :
    ∃ X : PartialAllocation (Fin 3) (Fin 3), IsComplete X ∧
      (partialEFXPredicate (additive triangle wt) X).val :=
  exists_isComplete_efx_of_graphical triangle triangle_loopless triangle_injective _
    (additive_irrelevant triangle wt)

-- Some graphical instance has a complete EFX allocation, and each of its complete EFX allocations
-- gives some edge to an agent that is not an endpoint.
example : ∃ (ends : Fin 6 → Sym2 (Fin 4)) (v : ValuationProfile (Fin 4) (Fin 6)),
    (∃ X : PartialAllocation (Fin 4) (Fin 6), IsComplete X ∧ (partialEFXPredicate v X).val) ∧
    ∀ X : PartialAllocation (Fin 4) (Fin 6), IsComplete X → (partialEFXPredicate v X).val →
      ∃ i, ∃ e ∈ X.val i, i ∉ ends e := by
  obtain ⟨ends, v, -, hloop, hinj, -, hirr, hno⟩ := exists_graphical_not_efx_orientation
  refine ⟨ends, v, exists_isComplete_efx_of_graphical ends hloop hinj v hirr,
    fun X hX hefx => ?_⟩
  by_contra h
  push Not at h
  exact hno ⟨X, hX, h, hefx⟩

end MathlibExtTest.GameTheory.FairDivision.EFXGraphicalValuations
