/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LambertWPrincipalBranch

/-!
# Tests for the principal real branch of the Lambert W function

Direct checks of `lambertW` by unfolding its definition: `W₀(0) = 0`, `W₀(2 e²) = 2` and
`W₀(2 e²) ≠ 1`, the value `-1` below the branch point (`W₀(-1) = -1 ≠ 0`), and the branch choice
`W₀(-2 e⁻²) ≠ -2` (the root `-2` of `y e^y = -2 e⁻²` lies on the lower branch). Further checks use
the characterization lemmas at `-e⁻¹`, `e` and `-e⁻²`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.SpecialFunctions.LambertWPrincipalBranch

open MetaMathlibExt Real

/-- `W₀(0) = 0`, by unfolding `lambertW`. -/
example : lambertW 0 = 0 := by
  unfold lambertW
  split_ifs with h
  · obtain ⟨-, hy0⟩ := h.choose_spec
    rw [lambertMap_apply] at hy0
    rcases mul_eq_zero.1 hy0 with h1 | h1
    · exact h1
    · exact absurd h1 (Real.exp_pos _).ne'
  · exact absurd ⟨0, by norm_num, by simp [lambertMap_apply]⟩ h

/-- `W₀(2 e²) = 2`, by unfolding `lambertW`. -/
example : lambertW (2 * Real.exp 2) = 2 := by
  unfold lambertW
  split_ifs with h
  · obtain ⟨hy, hy2⟩ := h.choose_spec
    exact lambertMap_strictMonoOn_Ici.injOn hy (by norm_num : (-1 : ℝ) ≤ 2)
      (by rw [hy2, lambertMap_apply])
  · exact absurd ⟨2, by norm_num, by rw [lambertMap_apply]⟩ h

/-- `W₀(2 e²) ≠ 1`: `1 · e¹ ≠ 2 e²`. -/
example : lambertW (2 * Real.exp 2) ≠ 1 := by
  intro h
  have h1 := lambertW_mul_exp (show -Real.exp (-1) ≤ 2 * Real.exp 2 by
    have := Real.exp_pos (-1); have := Real.exp_pos 2; linarith)
  rw [h, one_mul] at h1
  have : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.2 (by norm_num)
  linarith [Real.exp_pos 2]

/-- Below the branch point `-e⁻¹` there is no preimage, and `lambertW` takes the value `-1`. -/
example : lambertW (-1) = -1 := by
  unfold lambertW
  split_ifs with h
  · obtain ⟨y, -, hy⟩ := h
    have h1 := neg_exp_neg_one_le_lambertMap y
    rw [hy] at h1
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    linarith
  · rfl

/-- The value below the branch point is `-1`, not `0`. -/
example : lambertW (-1) ≠ 0 := by
  rw [lambertW_of_lt (by have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num); linarith)]
  norm_num

/-- Branch choice: `y e^y = -2 e⁻²` has the root `-2 < -1`, which `lambertW` does not choose. -/
example : lambertW (-2 * Real.exp (-2)) ≠ -2 := by
  unfold lambertW
  split_ifs with h
  · intro he
    have := h.choose_spec.1
    rw [he] at this
    norm_num at this
  · norm_num

/-- `W₀(-2 e⁻²)` is the root in `(-1, 0)`: it exceeds `-1` and is negative. -/
example : -1 < lambertW (-2 * Real.exp (-2)) ∧ lambertW (-2 * Real.exp (-2)) < 0 := by
  have hlt : -Real.exp (-1) < -2 * Real.exp (-2) := by
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    have h2 : Real.exp (-1) = Real.exp 1 * Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos (-2)]
  refine ⟨neg_one_lt_lambertW hlt, lt_of_le_of_ne (lambertW_nonpos (by
    nlinarith [Real.exp_pos (-2)])) fun h0 => ?_⟩
  have := lambertW_mul_exp (le_of_lt hlt)
  rw [h0, zero_mul] at this
  nlinarith [Real.exp_pos (-2)]

/-- `W₀(-e⁻¹) = -1` and `W₀(e) = 1`. -/
example : lambertW (-Real.exp (-1)) = -1 ∧ lambertW (1 * Real.exp 1) = 1 :=
  ⟨lambertW_neg_exp_neg_one, lambertW_mul_exp_self (by norm_num)⟩

/-- `lambertW_eq_iff` at `x = e`, `y = 1`. -/
example : lambertW (Real.exp 1) = 1 := by
  rw [lambertW_eq_iff (by have := Real.exp_pos (-1); have := Real.exp_pos 1; linarith)
    (by norm_num), one_mul]

/-- Strict monotonicity: `W₀(0) < W₀(e)`. -/
example : lambertW 0 < lambertW (Real.exp 1) :=
  lambertW_strictMonoOn (Set.mem_Ici.2 (by linarith [Real.exp_pos (-1)]))
    (Set.mem_Ici.2 (by linarith [Real.exp_pos (-1), Real.exp_pos 1])) (Real.exp_pos 1)

end MathlibExtTest.Analysis.SpecialFunctions.LambertWPrincipalBranch
