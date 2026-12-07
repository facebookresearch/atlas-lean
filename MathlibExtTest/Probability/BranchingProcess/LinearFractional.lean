/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearFractional

@[expose] public section

open MeasureTheory MathlibExt.Probability MathlibExt.Probability.GaltonWatson
open scoped ENNReal

namespace MathlibExtTest.Probability.BranchingProcess.LinearFractional

/-! ### The linear-fractional law -/

/-- `P(ξ = 0) = 1 - r`. -/
example : linearFractional (1 / 2) (3 / 5) 0 = ENNReal.ofReal (2 / 5) := by
  rw [linearFractional_apply (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [linearFractionalMass]

/-- `P(ξ = 3) = r p (1 - p) ^ 2`. -/
example : linearFractional (1 / 2) (3 / 5) 3 = ENNReal.ofReal (3 / 40) := by
  rw [linearFractional_apply (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [linearFractionalMass]

/-- Outside the parameter range the law is the point mass at `0`. -/
example : linearFractional 0 (1 / 2) = PMF.pure 0 := by
  simp [linearFractional]

/-! ### The tail of the branch lengths -/

/-- `P(H > 0) = 1`. -/
example : cppTail (1 / 2) (3 / 5) 1 0 = 1 := by norm_num [cppTail]

/-- `P(H > 1) = p`: two consecutive tips are sisters unless the first is the last child of its
mother, which happens with probability `p`. -/
example : cppTail (1 / 2) (3 / 5) 1 1 = 1 / 2 := by norm_num [cppTail]

/-- In the supercritical case the tail decreases to `0` (not checked here); here
`P(H > 2) = 5 / 16`. -/
example : cppTail (1 / 2) (3 / 5) 1 2 = 5 / 16 := by norm_num [cppTail]

/-- In the subcritical case (`r < p`) the tail decreases to `(p - r) / (1 - r) > 0`, the
probability that two consecutive tips never coalesce (not checked here); here `P(H > 1) = p`
again. -/
example : cppTail (3 / 5) (1 / 2) 1 1 = 3 / 5 := by norm_num [cppTail]

/-- Bernoulli sampling: `P(H_y > 1) = p / (p + y (1 - p))`. -/
example : cppTail (1 / 2) 1 (1 / 2) 1 = 2 / 3 := by norm_num [cppTail]

/-- The parameters `p_y = 1 - y (1 - p)` and `r_y = 1 - y (1 - p) + r - p` of `cppTail_eq_sampled`
need not be those of an offspring law: `r_y = 5 / 4` for `p = y = 1 / 2` and `r = 1`. -/
example : (1 : ℝ) - 1 / 2 * (1 - 1 / 2) + 1 - 1 / 2 = 5 / 4 := by norm_num

/-- And with the mean `r_y / p_y` in place of `m` the shape would give another tail:
`P(H_y > 1) = 2 / 3`, but the tail of `(p_y, r_y) = (3 / 4, 5 / 4)` at `1` is `3 / 4`. -/
example : cppTail (1 / 2) 1 (1 / 2) 1 ≠ cppTail (3 / 4) (5 / 4) 1 1 := by norm_num [cppTail]

/-! ### The coalescent point process stopped at depth `T` -/

/-- The tree `[T, x₁, x₂]` has probability `P(H > T) P(H = x₁) P(H = x₂)`. -/
example (F : ℕ → ℝ) : cppTreeProb F 3 [3, 1, 3] = F 3 * ((F 0 - F 1) * (F 2 - F 3)) := by
  simp [cppTreeProb]

/-- A branch length larger than the depth is impossible. -/
example (F : ℕ → ℝ) : cppTreeProb F 2 [2, 3] = 0 := by simp [cppTreeProb]

/-- The tree must start with the depth. -/
example (F : ℕ → ℝ) : cppTreeProb F 2 [1, 1] = 0 := by simp [cppTreeProb]

/-! ### The genealogy of a linear-fractional tree -/

/-- In generation `1`, `ξ = 3` children give the genealogy `[1, 1, 1]`, with probability
`P(ξ = 3) = r p (1 - p) ^ 2 = 3 / 40`. -/
example : genealogy (linearFractional (1 / 2) (3 / 5)) (PMF.pure true) 1 [1, 1, 1] =
    ENNReal.ofReal (3 / 40) := by
  rw [genealogy_linearFractional (y := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) zero_le_one (by simp)]
  norm_num [cppTail, cppTreeProb]

/-- `P(Z_2 = 1) = ∑_k P(ξ = k) k P(ξ = 1) P(ξ = 0) ^ (k - 1) = 0.09 / 0.8 ^ 2 = 9 / 64`. -/
example : genealogy (linearFractional (1 / 2) (3 / 5)) (PMF.pure true) 2 [2] =
    ENNReal.ofReal (9 / 64) := by
  rw [genealogy_linearFractional (y := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) zero_le_one (by simp)]
  norm_num [cppTail, cppTreeProb]

/-- With a sterile offspring law (`r = 0`) no tip of generation `1` exists. -/
example : genealogy (linearFractional (1 / 2) 0) (PMF.pure true) 1 [] = 1 := by
  rw [genealogy_linearFractional (y := 1) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) zero_le_one (by simp)]
  norm_num [cppTail]

/-- Given survival, the genealogy of generation `2` is `[2, 1, 2]` with probability
`P(H > 2) P(H = 1) P(H = 2)`. -/
example : (genealogy (linearFractional (1 / 2) (3 / 5)) (PMF.pure true) 2 [2, 1, 2]).toReal /
    (1 - (genealogy (linearFractional (1 / 2) (3 / 5)) (PMF.pure true) 2 []).toReal) =
    cppTail (1 / 2) (3 / 5) 1 2 * ((cppTail (1 / 2) (3 / 5) 1 0 - cppTail (1 / 2) (3 / 5) 1 1) *
      (cppTail (1 / 2) (3 / 5) 1 1 - cppTail (1 / 2) (3 / 5) 1 2)) := by
  rw [toReal_genealogy_linearFractional_div (y := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_pos (by simp) 2 (List.cons_ne_nil _ _)]
  simp [cppTreeProb]

/-- A Bernoulli(`1 / 2`) sample of the root: kept with probability `1 / 2`. -/
example {keep : PMF Bool} (hkeep : keep true = ENNReal.ofReal (1 / 2)) :
    genealogy (linearFractional (1 / 2) (3 / 5)) keep 0 [0] = ENNReal.ofReal (1 / 2) := by
  rw [genealogy_linearFractional (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hkeep]
  norm_num [cppTail, cppTreeProb]

/-! ### The number of tips and the generation sizes -/

/-- Given survival, `N_2` is geometric: `P(N_2 = 3 | N_2 ≥ 1) = P(H > 2) P(H ≤ 2) ^ 2`. -/
example : ((genealogy (linearFractional (1 / 2) (3 / 5)) (PMF.pure true) 2).map List.length
      3).toReal / (1 - (genealogy (linearFractional (1 / 2) (3 / 5)) (PMF.pure true) 2 []).toReal) =
    5 / 16 * (11 / 16) ^ 2 := by
  rw [toReal_map_length_genealogy_linearFractional_div (y := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) one_pos (by simp) 2 (by norm_num)]
  norm_num [cppTail]

/-- `P(Z_2 = 1) = 9 / 64` again, from the generation-size law. -/
example : law (linearFractional (1 / 2) (3 / 5)).toMeasure 2 {1} = ENNReal.ofReal (9 / 64) := by
  rw [law_linearFractional (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [cppTail]

/-- `Z_1` is the offspring number: `P(Z_1 = 3) = P(ξ = 3)`. -/
example : law (linearFractional (1 / 2) (3 / 5)).toMeasure 1 {3} = ENNReal.ofReal (3 / 40) := by
  rw [law_linearFractional (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [cppTail]

/-- For geometric offspring numbers (`r = 1`) the death rate `(1 - r) (log p - log r) / (p - r)` is
`0`: `Z_n` has the law at time `n` of a Yule process started from one individual. -/
example (n k : ℕ) : (law (linearFractional (1 / 2) 1).toMeasure n).real {k} =
    LinearBirthDeath.prob ((1 - 1 / 2) * (Real.log (1 / 2) - Real.log 1) / (1 / 2 - 1)) 0 n k := by
  rw [law_linearFractional_real_eq_prob (by norm_num) (by norm_num) one_pos le_rfl (by norm_num)]
  norm_num

end MathlibExtTest.Probability.BranchingProcess.LinearFractional
