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
example : cost (1 / 2 : ℝ) ({∅} : Finset (Finset (Fin 3))) = 1 := by
  apply le_antisymm
  · simpa [ecost] using
      cost_le_ecost (q := (1 / 2 : ℝ)) (G := {∅}) (H := {∅}) fun S hS => ⟨∅, by simp, by simp_all⟩
  · refine le_cost fun G hG => ?_
    obtain ⟨T, hT, hTS⟩ := hG ∅ (mem_singleton_self _)
    obtain rfl := subset_empty.mp hTS
    simpa [ecost] using single_le_sum (f := fun T : Finset (Fin 3) => (1 / 2 : ℝ) ^ T.card)
      (fun _ _ => by positivity) hT

/-- The first round's error term is `1 / 6`. -/
example : sigma 6 1 = 1 / 6 := by
  norm_num [sigma, sTerm]

/-- The finite-sum bound for a single `r`-set `S`: its only covers contain a subset of `S`, so its
`q`-cost is `q ^ r`, and for `q ^ r > 1 / 2` a `p`-biased subset with `p ≥ 6 q log₂(2r)` contains
`S` with probability greater than `1 / 2`. -/
example {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hcost : 1 / 2 < cost q {(univ : Finset (Fin 2))})
    (hp : 6 * q * Real.logb 2 (2 * 2) ≤ p) (hp1 : p ≤ 1) :
    1 / 2 < upProb p {(univ : Finset (Fin 2))} :=
  half_lt_upProb hq0 hq1 (r := 2) (by norm_num) _ (by simp) hcost (by exact_mod_cast hp) hp1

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
