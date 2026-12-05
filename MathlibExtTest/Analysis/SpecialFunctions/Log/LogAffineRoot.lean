/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Log.LogAffineRoot
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.Analysis.SpecialFunctions.Log.LogAffineRoot`

The gap `Real.logAffineGap` is evaluated by unfolding at points where `Λ`, `c` and `x` play
distinguishable roles. The root `Real.logAffineRoot` is computed by unfolding its infimum: at
`Λ = 1` and `c = 1 + e⁻¹` it is `e⁻¹` (and not `1 / 2`), at `Λ = -1`, `c = 2` the set is empty,
so Lean's infimum gives `0`, and at `Λ = 0`, `c = 2` the set is `{1}`, so the root is `1`. The main
results are then applied at the first parameters.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.SpecialFunctions.Log.LogAffineRoot

open Real Set

/-- Unfolding the gap at `Λ = 2`, `c = 3`, `x = 1`: `-log 1 - 2 (3 - 1) = -4`. -/
theorem logAffineGap_two_three_one : logAffineGap 2 3 1 = -4 := by
  simp only [logAffineGap, log_one]
  norm_num

/-- The gap is not the sign-flipped `-log x + Λ (c - x)` (value `4`) nor `-log x - c (Λ - x)`
(value `-3`). -/
theorem logAffineGap_two_three_one_ne : logAffineGap 2 3 1 ≠ 4 ∧ logAffineGap 2 3 1 ≠ -3 := by
  rw [logAffineGap_two_three_one]
  norm_num

/-- Unfolding the gap off `x = 1`: `-log e⁻¹ - (2 - e⁻¹) = e⁻¹ - 1`. -/
theorem logAffineGap_one_two_exp : logAffineGap 1 2 (exp (-1)) = exp (-1) - 1 := by
  simp only [logAffineGap, log_exp]
  ring

/-- `e⁻¹ < 1`. -/
theorem exp_neg_one_lt_one : exp (-1 : ℝ) < 1 := exp_lt_one_iff.2 (by norm_num)

/-- Unfolding the root: at `Λ = 1` and `c = 1 + e⁻¹`, the infimum of the `x ∈ (0, 1]` with
`-log x - (1 + e⁻¹ - x) ≤ 0` is `e⁻¹`. Below `e⁻¹`, writing `x = e⁻¹ e^{1 + log x}` and
`e^{1 + log x} ≥ 2 + log x` gives a positive gap. -/
theorem logAffineRoot_one_eq : logAffineRoot 1 (1 + exp (-1)) = exp (-1) := by
  have he0 : 0 < exp (-1 : ℝ) := exp_pos _
  have hmem : exp (-1) ∈ {x ∈ Ioc (0 : ℝ) 1 | logAffineGap 1 (1 + exp (-1)) x ≤ 0} :=
    ⟨⟨he0, exp_neg_one_lt_one.le⟩, by simp [logAffineGap, log_exp]⟩
  have hlow : ∀ x ∈ {x ∈ Ioc (0 : ℝ) 1 | logAffineGap 1 (1 + exp (-1)) x ≤ 0},
      exp (-1) ≤ x := by
    rintro x ⟨⟨hx0, -⟩, hg⟩
    refine not_lt.1 fun hlt => ?_
    have hy : log x < -1 := by
      have := log_lt_log hx0 hlt
      rwa [log_exp] at this
    have hsplit : exp (-1) * exp (1 + log x) = x := by
      rw [← exp_add]
      ring_nf
      exact exp_log hx0
    have hb : exp (-1) * (1 + log x + 1) ≤ x :=
      calc exp (-1) * (1 + log x + 1) ≤ exp (-1) * exp (1 + log x) :=
            mul_le_mul_of_nonneg_left (add_one_le_exp _) he0.le
        _ = x := hsplit
    have hpos : 0 < (-log x - 1) * (1 - exp (-1)) :=
      mul_pos (by linarith) (by linarith [exp_neg_one_lt_one])
    simp only [logAffineGap] at hg
    nlinarith
  unfold logAffineRoot
  exact le_antisymm (csInf_le ⟨0, fun x hx => hx.1.1.le⟩ hmem) (le_csInf ⟨_, hmem⟩ hlow)

/-- The root at `Λ = 1`, `c = 1 + e⁻¹` is not `1 / 2`, since `e⁻¹ < 1 / 2`. -/
theorem logAffineRoot_one_ne_half : logAffineRoot 1 (1 + exp (-1)) ≠ 1 / 2 := by
  rw [logAffineRoot_one_eq]
  have he : (2 : ℝ) < exp 1 := by
    have := add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have : exp (-1 : ℝ) < 1 / 2 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
    norm_num
    exact he
  exact this.ne

/-- Lean's convention for an empty set: at `Λ = -1`, `c = 2` the gap
`-log x + (2 - x)` is positive on `(0, 1]`, so the root is the infimum `0` of the empty set. -/
theorem logAffineRoot_neg_one_two : logAffineRoot (-1) 2 = 0 := by
  have hempty : {x ∈ Ioc (0 : ℝ) 1 | logAffineGap (-1) 2 x ≤ 0} = ∅ := by
    ext x
    refine ⟨fun ⟨⟨hx0, hx1⟩, hg⟩ => ?_, fun h => ((mem_empty_iff_false x).1 h).elim⟩
    have := log_nonpos hx0.le hx1
    simp only [logAffineGap] at hg
    linarith
  unfold logAffineRoot
  rw [hempty, Real.sInf_empty]

/-- At `Λ = 0` the gap is `-log x`, which is nonpositive on `(0, 1]` only at `x = 1`, so the
root is `1`: the set contains its right end, and its points are those with a gap `≤ 0`, not only
`< 0`. -/
theorem logAffineRoot_zero_two : logAffineRoot 0 2 = 1 := by
  have hset : {x ∈ Ioc (0 : ℝ) 1 | logAffineGap 0 2 x ≤ 0} = {1} := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioc, mem_singleton_iff, logAffineGap, zero_mul, sub_zero,
      neg_nonpos]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hg⟩
      refine le_antisymm hx1 (not_lt.1 fun h => ?_)
      exact absurd hg (not_le.2 (log_neg hx0 h))
    · rintro rfl
      norm_num
  unfold logAffineRoot
  rw [hset, csInf_singleton]

/-- The unique zero in `(0, 1)` at `Λ = 1`, `c = 1 + e⁻¹` is `e⁻¹`, by the module's
characterization of the root. -/
theorem eq_exp_of_zero {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (h0 : logAffineGap 1 (1 + exp (-1)) x = 0) : x = exp (-1) := by
  rw [← logAffineRoot_one_eq]
  exact eq_logAffineRoot_of_logAffineGap_eq_zero one_pos
    (by linarith [exp_pos (-1 : ℝ)]) hx hx1 h0

/-- The sign pattern at `Λ = 1`, `c = 1 + e⁻¹`: the gap is positive at `e⁻² < e⁻¹` and negative
at `1`. -/
theorem logAffineGap_signs :
    0 < logAffineGap 1 (1 + exp (-1)) (exp (-2)) ∧ logAffineGap 1 (1 + exp (-1)) 1 < 0 := by
  have hc : (1 : ℝ) < 1 + exp (-1) := by linarith [exp_pos (-1 : ℝ)]
  refine ⟨logAffineGap_pos_of_lt_logAffineRoot one_pos hc (exp_pos _) ?_,
    logAffineGap_neg_of_logAffineRoot_lt one_pos hc ?_ le_rfl⟩
  · rw [logAffineRoot_one_eq]
    exact exp_lt_exp.2 (by norm_num)
  · rw [logAffineRoot_one_eq]
    exact exp_neg_one_lt_one

/-- A larger `Λ` gives a smaller root: `logAffineRoot 2 (1 + e⁻¹) < e⁻¹`. -/
theorem logAffineRoot_two_lt : logAffineRoot 2 (1 + exp (-1)) < exp (-1) := by
  have h := strictAntiOn_logAffineRoot (c := 1 + exp (-1)) (by linarith [exp_pos (-1 : ℝ)])
    (mem_Ioi.2 one_pos) (mem_Ioi.2 two_pos) one_lt_two
  simp only at h
  rwa [logAffineRoot_one_eq] at h

end MathlibExtTest.Analysis.SpecialFunctions.Log.LogAffineRoot
