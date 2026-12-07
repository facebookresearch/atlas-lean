/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.ParabolicMinimumPrinciple
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

open Set

private theorem hasDerivAt_sq_add_const (x c : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 2 + c) (2 * x) x := by
  simpa using (hasDerivAt_pow 2 x).add_const c

private theorem hasDerivAt_deriv_sq_add_const (x c : ℝ) :
    HasDerivAt (deriv (fun y : ℝ => y ^ 2 + c)) 2 x := by
  have h : deriv (fun y : ℝ => y ^ 2 + c) = (fun y : ℝ => 2 * y) :=
    funext fun y => (hasDerivAt_sq_add_const y c).deriv
  rw [h]
  exact hasDerivAt_const_mul 2

-- The diffusion and drift are discontinuous, and the diffusion vanishes on a half-line.
private theorem variable_coefficients (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : 0 ≤ x ^ 2 + 2 * (1 - t) := by
  refine Real.nonneg_of_parabolic_inequality
    (fun s y => y ^ 2 + 2 * (1 - s)) (fun _ _ => -2) (fun _ y => 2 * y) (fun _ _ => 2)
    (fun _ y => if y ≤ 0 then 1 else 0) (fun _ y => if y ≤ 0 then 0 else -1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht x
  · have hc : Continuous (fun p : ℝ × ℝ => p.2 ^ 2 + 2 * (1 - p.1)) :=
      (continuous_snd.pow 2).add (continuous_const.mul (continuous_const.sub continuous_fst))
    exact hc.continuousOn
  · intro y
    simpa using sq_nonneg y
  · intro s _ y
    have hd : HasDerivAt (fun r : ℝ => y ^ 2 + 2 * (1 - r)) (-2) s := by
      simpa using (((hasDerivAt_id s).const_sub 1).const_mul 2).const_add (y ^ 2)
    exact hd.hasDerivWithinAt
  · exact fun s _ y => hasDerivAt_sq_add_const y (2 * (1 - s))
  · exact fun s _ y => hasDerivAt_deriv_sq_add_const y (2 * (1 - s))
  · intro _ _ y
    by_cases hy : y ≤ 0 <;> simp [hy]
  · intro _ _ y _
    by_cases hy : y ≤ 0
    · norm_num [hy]
    · simp [hy]
      linarith
  · refine ⟨1, zero_le_one, ?_, ?_⟩
    · intro _ _ y
      by_cases hy : y ≤ 0 <;> norm_num [hy]
    · intro s hs y
      nlinarith [hs.2, abs_nonneg y, sq_nonneg y]

-- On a one-point time interval, all derivative hypotheses have empty time domain.
private theorem singleton_time_interval (a x : ℝ) : 0 ≤ (fun (_ : ℝ) (y : ℝ) => y ^ 2) a x := by
  refine Real.nonneg_of_parabolic_inequality
    (a := a) (b := a) (fun _ y => y ^ 2)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    ?_ sq_nonneg ?_ ?_ ?_ ?_ ?_ ?_ a (by simp) x
  · have hc : Continuous (fun p : ℝ × ℝ => p.2 ^ 2) := continuous_snd.pow 2
    exact hc.continuousOn
  · simp
  · simp
  · simp
  · simp
  · simp
  · refine ⟨0, le_rfl, by simp, ?_⟩
    intro _ _ y
    simpa using sq_nonneg y

-- For the same interval and drift zero, negative diffusion admits a negative value.
private theorem negative_diffusion_counterexample :
    let f := fun (t x : ℝ) => x ^ 2 + (t - 1)
    ContinuousOn (Function.uncurry f) (Icc 0 1 ×ˢ (univ : Set ℝ)) ∧
      (∀ x : ℝ, 0 ≤ f 1 x) ∧
      (∀ t ∈ Ico 0 1, ∀ x : ℝ,
        HasDerivWithinAt (fun s => f s x) 1 (Ioi t) t ∧
          HasDerivAt (f t) (2 * x) x ∧ HasDerivAt (deriv (f t)) 2 x ∧
          (f t x < 0 → 1 + (-1 : ℝ) * 2 + 0 * (2 * x) ≤ 0)) ∧
      ((-1 : ℝ) ≤ 1 ∧ |(0 : ℝ)| ≤ 1) ∧
      (∀ t ∈ Icc 0 1, ∀ x : ℝ, -(1 : ℝ) * (1 + |x|) ≤ f t x) ∧
      (0 : ℝ) ∈ Icc 0 1 ∧ f 0 0 < 0 := by
  dsimp only
  refine ⟨?_, fun x => ?_, ?_, by norm_num, ?_, by norm_num, by norm_num⟩
  · have hc : Continuous (fun p : ℝ × ℝ => p.2 ^ 2 + (p.1 - 1)) :=
      (continuous_snd.pow 2).add (continuous_fst.sub continuous_const)
    exact hc.continuousOn
  · simpa using sq_nonneg x
  · intro t _ x
    refine ⟨?_, hasDerivAt_sq_add_const x (t - 1),
      hasDerivAt_deriv_sq_add_const x (t - 1), fun _ => by norm_num⟩
    have hd : HasDerivAt (fun s : ℝ => x ^ 2 + (s - 1)) 1 t := by
      simpa only [id_eq] using ((hasDerivAt_id t).sub_const 1).const_add (x ^ 2)
    exact hd.hasDerivWithinAt
  · intro t ht x
    nlinarith [ht.1, sq_nonneg x, abs_nonneg x]
