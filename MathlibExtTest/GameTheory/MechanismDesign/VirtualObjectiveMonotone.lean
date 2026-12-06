/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.VirtualObjectiveMonotone
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Tests for the monotonicity of the virtual objective

Curves `r = min (2q) (1 - q)` and `s = min (2q) ((3/2)(1 - q))`, with `r ≤ s` on `[0, 1]` and
`r(0) = s(0) = 0`.
* Threshold identity at `y = 1`: `∫_{(1,∞)} Pr[Φ_r ≥ x] dx = 1/3` (maximizer `1/3`) and
  `∫_{(1,∞)} Pr[Φ_s ≥ x] dx = 3/7` (maximizer `3/7`), so the monotonicity is strict here.
* Control for the domination hypothesis: with the roles of `r` and `s` exchanged, the inequality
  fails (`3/7 > 1/3`).
* Monotonicity of the two-buyer virtual objective when buyer `0`'s curve `r` is raised to `s`.
* A negative threshold `y = -1` (a derived extension of the source's statement):
  `∫_{(-1,∞)} Pr[Φ_r ≥ x] dx = 1`, and the part over `(-1, 0]` is `1/3`.
-/

open MeasureTheory Set Filter
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExtTest.GameTheory.MechanismDesign.VirtualObjectiveMonotone

private lemma concave_affine (s u : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => s + u * q) :=
  ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq (by
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring)⟩

/-- The curve `min (m q) (k (1 - q))`. -/
private noncomputable def t (m k q : ℝ) : ℝ := min (m * q) (k * (1 - q))

private lemma t_concave (m k : ℝ) : ConcaveOn ℝ (Icc 0 1) (t m k) := by
  refine ((concave_affine 0 m).inf (concave_affine k (-k))).congr fun q _ => ?_
  change min (0 + m * q) (k + -k * q) = min (m * q) (k * (1 - q))
  congr 1 <;> ring

private lemma t_cont (m k : ℝ) : ContinuousOn (t m k) (Icc 0 1) := by unfold t; fun_prop

private lemma r_le_s : ∀ q ∈ Icc (0 : ℝ) 1, t 2 1 q ≤ t 2 (3 / 2) q := by
  intro q hq
  simp only [t]
  exact min_le_min le_rfl (by nlinarith [hq.2])

private lemma int_r : ∫ x in Ioi (1 : ℝ), (virtualLaw (t 2 1)).real (Ici x) = 1 / 3 := by
  have h := add_setIntegral_virtualLaw_real_Ici_eq_sub (t_concave 2 1) (t_cont 2 1)
    (y := 1) (q := 1 / 3) ⟨by norm_num, by norm_num⟩ (fun x hx => by
      simp only [t]
      rcases le_total x (1 / 3) with h | h
      · rw [min_eq_left (by linarith)]; norm_num; linarith
      · rw [min_eq_right (by linarith)]; norm_num; linarith)
  norm_num [t] at h
  linarith

private lemma int_s : ∫ x in Ioi (1 : ℝ), (virtualLaw (t 2 (3 / 2))).real (Ici x) = 3 / 7 := by
  have h := add_setIntegral_virtualLaw_real_Ici_eq_sub (t_concave 2 (3 / 2)) (t_cont 2 (3 / 2))
    (y := 1) (q := 3 / 7) ⟨by norm_num, by norm_num⟩ (fun x hx => by
      simp only [t]
      rcases le_total x (3 / 7) with h | h
      · rw [min_eq_left (by linarith)]; norm_num; linarith
      · rw [min_eq_right (by linarith)]; norm_num; linarith)
  norm_num [t] at h
  linarith

/-- The threshold integrals at `y = 1` are `1/3` and `3/7`. -/
example : ∫ x in Ioi (1 : ℝ), (virtualLaw (t 2 1)).real (Ici x) <
    ∫ x in Ioi (1 : ℝ), (virtualLaw (t 2 (3 / 2))).real (Ici x) := by
  rw [int_r, int_s]; norm_num

/-- The public monotonicity theorem on this pair. -/
example : t 2 1 0 + ∫ x in Ioi (1 : ℝ), (virtualLaw (t 2 1)).real (Ici x) ≤
    t 2 (3 / 2) 0 + ∫ x in Ioi (1 : ℝ), (virtualLaw (t 2 (3 / 2))).real (Ici x) :=
  add_setIntegral_virtualLaw_real_Ici_mono (t_concave _ _) (t_cont _ _) (t_concave _ _)
    (t_cont _ _) r_le_s 1

/-- Control: without `r ≤ s` the conclusion fails; with the roles exchanged it is false. -/
example : ¬ (t 2 (3 / 2) 0 + ∫ x in Ioi (1 : ℝ), (virtualLaw (t 2 (3 / 2))).real (Ici x) ≤
    t 2 1 0 + ∫ x in Ioi (1 : ℝ), (virtualLaw (t 2 1)).real (Ici x)) := by
  rw [int_r, int_s]; norm_num [t]

/-- Raising buyer `0` from `r` to `s` in a two-buyer instance does not lower the objective. -/
example : ∑ i : Fin 2, ![t 2 1, t 2 1] i 0 +
      ∫ x in Ioi 0, (1 - ∏ i : Fin 2, (1 - (virtualLaw (![t 2 1, t 2 1] i)).real (Ici x))) ≤
    ∑ i : Fin 2, Function.update ![t 2 1, t 2 1] 0 (t 2 (3 / 2)) i 0 +
      ∫ x in Ioi 0, (1 - ∏ i : Fin 2,
        (1 - (virtualLaw (Function.update ![t 2 1, t 2 1] 0 (t 2 (3 / 2)) i)).real (Ici x))) :=
  sum_add_integral_virtualLaw_le_update (r := ![t 2 1, t 2 1])
    (fun i => by fin_cases i <;> exact t_concave _ _) (fun i => by fin_cases i <;> exact t_cont _ _)
    0 (t_concave _ _) (t_cont _ _) (by simpa using r_le_s)

/-! ### A negative threshold (derived extension, not a statement of the source)

At `y = -1` the function `x ↦ r(x) + x = min (3x) 1` is maximized at `q = 1`, so
`∫_{(-1,∞)} Pr[Φ_r ≥ x] dx = 1`. With `∫_{(0,∞)} Pr[Φ_r ≥ x] dx = 2/3` (maximizer `1/3` at `y = 0`)
the part over `(-1, 0]` is `1/3`: `Φ_r` is negative, equal to `-1`, on the decreasing part of `r`,
which has probability `2/3`, and nonnegative with probability `1/3`. -/

private lemma int_r_neg : ∫ x in Ioi (-1 : ℝ), (virtualLaw (t 2 1)).real (Ici x) = 1 := by
  have h := add_setIntegral_virtualLaw_real_Ici_eq_sub (t_concave 2 1) (t_cont 2 1)
    (y := -1) (q := 1) ⟨zero_le_one, le_rfl⟩ (fun x _ => by
      have h1 := min_le_right (2 * x) (1 * (1 - x))
      have h2 : t 2 1 1 = 0 := by norm_num [t]
      rw [h2]; simp only [t]; linarith)
  norm_num [t] at h
  linarith

private lemma int_r_zero : ∫ x in Ioi (0 : ℝ), (virtualLaw (t 2 1)).real (Ici x) = 2 / 3 := by
  have h := add_setIntegral_virtualLaw_real_Ici_eq_sub (t_concave 2 1) (t_cont 2 1)
    (y := 0) (q := 1 / 3) ⟨by norm_num, by norm_num⟩ (fun x _ => by
      simp only [t]
      rcases le_total x (1 / 3) with h | h
      · rw [min_eq_left (by linarith)]; norm_num; linarith
      · rw [min_eq_right (by linarith)]; norm_num; linarith)
  norm_num [t] at h
  linarith

/-- The threshold identity at `y = -1`. -/
example : ∫ x in Ioi (-1 : ℝ), (virtualLaw (t 2 1)).real (Ici x) = 1 := int_r_neg

/-- The difference between the thresholds `-1` and `0` is `1/3`. -/
example : (∫ x in Ioi (-1 : ℝ), (virtualLaw (t 2 1)).real (Ici x)) -
    ∫ x in Ioi (0 : ℝ), (virtualLaw (t 2 1)).real (Ici x) = 1 / 3 := by
  have h1 := int_r_neg
  have h2 := int_r_zero
  linarith

#print axioms add_setIntegral_virtualLaw_real_Ici_eq_sub
#print axioms add_setIntegral_virtualLaw_real_Ici_mono
#print axioms add_integral_mul_virtualLaw_real_Ici_mono
#print axioms sum_add_integral_virtualLaw_le_update

end MathlibExtTest.GameTheory.MechanismDesign.VirtualObjectiveMonotone
