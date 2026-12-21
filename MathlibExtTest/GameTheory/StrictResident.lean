/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.StrictResident
import Mathlib.Tactic

open Convexity MathlibExt.GameTheory
open LemkeHowsonWanted EvolutionaryGame StrictResident

namespace MathlibExtTest.GameTheory.StrictResident

private abbrev matrix : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 2]]
private noncomputable def mix : StdSimplex ℝ (Fin 2) :=
  .duple 0 1 (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)

-- The uniform barrier is one third. A pure alternative ties there and beats the resident above
-- it, while a genuinely mixed type still loses at a share of two thirds.
example : advantage matrix 0 (.single 1) (1 / 3) = 0 ∧
    advantage matrix 0 (.single 1) (2 / 3) = -1 ∧ advantage matrix 0 mix (2 / 3) = 1 / 8 := by
  norm_num [advantage, matrix, mix, bilinPayoff, Fin.sum_univ_two, StdSimplex.weights_duple,
    Finsupp.single_apply]

-- The quantitative bound with gap `1` and range `2` already gives that positivity: the mix puts
-- mass `t = 1/4` off the resident action, so `e * t = 1/6 < 1/3` although `e = 2/3 > 1/3`.
example : 0 < advantage matrix 0 mix (2 / 3) := by
  have hm : mix.weights 0 = 3 / 4 := by norm_num [mix, StdSimplex.weights_duple]
  have hne : mix ≠ .single 0 := by
    intro h; have := congrArg (fun q : StdSimplex ℝ (Fin 2) => q.weights 0) h
    norm_num [hm, StdSimplex.weights_single] at this
  refine (advantage_bound matrix 0 1 2 one_pos zero_le_two ?_ ?_ mix (2 / 3)
    ⟨by norm_num, by norm_num⟩).2 hne ?_
  · intro j hj; fin_cases j <;> simp_all [matrix]
  · intro j k hj hk; fin_cases j <;> fin_cases k <;> simp_all [matrix]
  · norm_num [hm]

-- A singleton has no distinct mutant and no nonresident minimum to take.
example (A : Unit → Unit → ℝ) : IsEvolutionarilyStable (bilinPayoff A) (.single ()) :=
  (ess_and_common_share A () (fun j hj => (hj (Subsingleton.elim j ())).elim)).1

-- Strictness of the resident column is sufficient, not necessary. All types tie against pure
-- zero here, but every genuinely different mixed type strictly loses the second ESS comparison.
private abbrev tied : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![0, 0]]

example : tied 0 0 = tied 1 0 ∧ IsEvolutionarilyStable (bilinPayoff tied) (.single 0) := by
  refine ⟨rfl, fun q hq => Or.inr ⟨?_, ?_⟩⟩
  · simp [bilinPayoff, Fin.sum_univ_two, tied, Finsupp.single_apply]
  · have h₁ : 0 < q.weights 1 := by
      by_contra! hn; have hz := le_antisymm hn (q.nonneg 1)
      apply hq; apply StdSimplex.ext; apply Finsupp.ext; intro i
      fin_cases i
      · simp [StdSimplex.weights_single]; linarith [q.total_fin_two]
      · simpa [StdSimplex.weights_single, Finsupp.single_apply] using hz
    have hw : q.weights 0 = 1 - q.weights 1 := by linarith [q.total_fin_two]
    simp [bilinPayoff, Fin.sum_univ_two, tied, Finsupp.single_apply, hw]
    nlinarith only [sq_pos_of_pos h₁]

#print axioms MathlibExt.GameTheory.StrictResident.advantage_bound
#print axioms MathlibExt.GameTheory.StrictResident.ess_and_common_share
#print axioms MathlibExt.GameTheory.StrictResident.sharp_two_actions
#print axioms MathlibExt.GameTheory.StrictResident.countable_obstruction

end MathlibExtTest.GameTheory.StrictResident
