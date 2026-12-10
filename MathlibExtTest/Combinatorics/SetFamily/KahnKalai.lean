/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SetFamily.KahnKalai.Threshold

@[expose] public section

open Finset KahnKalai ProbabilityTheory

namespace MathlibExtTest.Combinatorics.SetFamily.KahnKalai

/-- A family containing the empty set has `q`-cost `1`: every cover must contain `∅`. -/
theorem cost_singleton_empty {q : ℝ} (hq : 0 ≤ q) :
    cost q ({∅} : Finset (Finset (Fin 3))) = 1 := by
  apply le_antisymm
  · simpa [ecost] using
      cost_le_ecost (q := q) (G := {∅}) (H := {∅}) fun S hS => ⟨∅, by simp, by simp_all⟩
  · refine le_cost fun G hG => ?_
    obtain ⟨T, hT, hTS⟩ := hG ∅ (mem_singleton_self _)
    obtain rfl := subset_empty.mp hTS
    simpa [ecost] using single_le_sum (f := fun T : Finset (Fin 3) => q ^ T.card)
      (fun _ _ => by positivity) hT

/-- Minimal fragments drop the non-minimal ones: against `W = ∅`, the fragments of
`{{0}, {0, 1}}` are its members, and only `{0}` is minimal. -/
example : minFragments ({{0}, {0, 1}} : Finset (Finset (Fin 2))) ∅ = {{0}} := by
  decide

/-- Fragments against `W = {1}` of `{{0, 1}, {1, 2}}` are `{0}` and `{2}`, both minimal and
small for `m = 2`. -/
example : smallFragments 2 ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) {1} = {{0}, {2}} ∧
    largeFragments 2 ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) {1} = ∅ := by
  decide

/-- A `p`-biased subset of `Fin 3` contains `univ` with probability `p ^ 3`. -/
example (p : ℝ) : upProb p {(univ : Finset (Fin 3))} = p ^ 3 := by
  simp [upProb, bweight, univ_subset_iff, filter_eq']

/-- The first round's error term is `1 / 6`. -/
example : errorSum 6 1 = 1 / 6 := by
  norm_num [errorSum, roundError]

/-- The finite-sum bound for `{∅}`, whose `q`-cost is `1`: here `q = 1 / 12`, `r = 1` and
`p = 1 / 2 = 6 q log₂ 2`. -/
example : 1 / 2 < upProb (1 / 2 : ℝ) ({∅} : Finset (Finset (Fin 3))) := by
  refine half_lt_upProb_of_half_lt_cost (q := 1 / 12) (by norm_num) (by norm_num) le_rfl _
    (by simp) (by rw [cost_singleton_empty (by norm_num)]; norm_num) ?_ (by norm_num)
  norm_num [Real.logb_self_eq_one]

/-- The final bound applies to every family of subsets of a finite type with sets of size at most
`r ≥ 1`, here the edges of a triangle. -/
example :
    ((sSup {p : unitInterval | p ∈ Set.Ioo 0 1 ∧
        setBer(Set.univ, p).real
          (upperClosure {s : Set (Fin 3) | s.ncard = 2} : Set (Set (Fin 3))) ≤ 2⁻¹} :
          unitInterval) : ℝ) ≤
      6 * ((sSup {q : unitInterval | q ∈ Set.Ioo (0 : unitInterval) 1 ∧
        ∃ G : Finset (Set (Fin 3)),
          (∀ T ∈ (upperClosure {s : Set (Fin 3) | s.ncard = 2} : Set (Set (Fin 3))),
            ∃ S ∈ G, S ⊆ T) ∧ ∑ S ∈ G, (q : ℝ) ^ S.ncard ≤ 2⁻¹} : unitInterval) : ℝ) *
        Real.logb 2 (2 * (2 : ℕ)) :=
  threshold_le_six_mul_expectationThreshold _ (by norm_num) fun _ hS => hS.le

end MathlibExtTest.Combinatorics.SetFamily.KahnKalai
