/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.HullRaiseReceipt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for the feasible raise of Case I.1

One buyer with the curve `r = min (2q) (min (1/4 + q) (1 - q))` (shape of Lemma 2, `a = 3/8`,
peak `5/8`). Every posted price earns at most `5/8 < 1`, `r(0) = 0`, and the supporting line at
`q₀ = 1/3` has intercept `1/4 > r(0)`; with `β = 3/2 < r(1/3)/(1/3) = 7/4` the first bullet gives a
raised intercept `c > 0` that keeps the instance feasible and the curve Lemma-2-shaped.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.HullRaiseReceipt

private lemma concave_affine (s u : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => s + u * q) :=
  ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq (by
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring)⟩

/-- The curve `min (2q) (min (1/4 + q) (1 - q))`: slope `2` on `[0, 1/4]`, slope `1` on
`[1/4, 3/8]`, then linear to `(1, 0)`; peak `5/8` at `a = 3/8`. -/
private noncomputable def r (q : ℝ) : ℝ := min (2 * q) (min (1 / 4 + q) (1 - q))

private lemma r_concave : ConcaveOn ℝ (Icc 0 1) r := by
  refine ((concave_affine 0 2).inf ((concave_affine (1 / 4) 1).inf
    (concave_affine 1 (-1)))).congr fun q _ => ?_
  change min (0 + 2 * q) (min (1 / 4 + 1 * q) (1 + -1 * q)) =
    min (2 * q) (min (1 / 4 + q) (1 - q))
  congr 1
  · ring
  · congr 1 <;> ring

private lemma r_cont : ContinuousOn r (Icc 0 1) := by unfold r; fun_prop
private lemma r0 : r 0 = 0 := by norm_num [r]
private lemma r_mid {q : ℝ} (h1 : 1 / 4 ≤ q) (h2 : q ≤ 3 / 8) : r q = 1 / 4 + q := by
  simp only [r]
  rw [min_eq_left (show 1 / 4 + q ≤ 1 - q by linarith),
    min_eq_right (show 1 / 4 + q ≤ 2 * q by linarith)]
private lemma r_tail {q : ℝ} (h1 : 3 / 8 ≤ q) : r q = 1 - q := by
  simp only [r]
  rw [min_eq_right (show 1 - q ≤ 1 / 4 + q by linarith),
    min_eq_right (show 1 - q ≤ 2 * q by linarith)]
private lemma r_a : r (3 / 8) = 5 / 8 := by rw [r_tail le_rfl]; norm_num
private lemma r_mono : MonotoneOn r (Icc 0 (3 / 8)) := by
  intro x hx y hy hxy
  simp only [r]
  rw [min_eq_left (by linarith [hx.2] : 1 / 4 + x ≤ 1 - x),
    min_eq_left (by linarith [hy.2] : 1 / 4 + y ≤ 1 - y)]
  exact min_le_min (by linarith) (by linarith)
private lemma r_lin : ∀ q ∈ Icc (3 / 8 : ℝ) 1, r q = r (3 / 8) * (1 - q) / (1 - 3 / 8) := by
  intro q hq; rw [r_tail hq.1, r_a]; ring
private lemma r_le (q : ℝ) : r q ≤ 5 / 8 := by
  simp only [r]
  rcases le_total q (3 / 8) with h | h
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))

private lemma slope_third : rightSlope r (1 / 3) = 1 := by
  have h0 : HasDerivWithinAt (fun x : ℝ => 1 / 4 + x) 1 (Ioi (1 / 3)) (1 / 3) := by
    exact (hasDerivWithinAt_id (1 / 3 : ℝ) (Ioi (1 / 3))).const_add (1 / 4)
  have hd : HasDerivWithinAt r 1 (Ioi (1 / 3)) (1 / 3) := by
    refine h0.congr_of_eventuallyEq ?_ (r_mid (by norm_num) (by norm_num))
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 3 : ℝ) < 3 / 8 by norm_num)] with x hx
    exact r_mid (by linarith [hx.1]) hx.2.le
  exact hd.derivWithin (uniqueDiffWithinAt_Ioi _)

private lemma intercept_third : supportIntercept r (1 / 3) = 1 / 4 := by
  simp only [supportIntercept, slope_third, r_mid (show (1 / 4 : ℝ) ≤ 1 / 3 by norm_num)
    (show (1 / 3 : ℝ) ≤ 3 / 8 by norm_num)]
  norm_num

private lemma receipt_le (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) ≤ 5 / 8 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_one,
    valueLaw_real_Iio r_concave r_cont (by rw [r0])]
  have hm := sellQuantile_mem r_cont (by rw [r0]) p
  have := hm.2.trans (r_le _)
  linarith

/-- The first bullet on a real one-buyer instance. -/
example : ∃ c > r 0, ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi
    (fun i => valueLaw (Function.update (fun _ : Fin 1 => r) 0 (interceptHull r c) i)) ≤ 1 := by
  obtain ⟨c, hc, hf, -⟩ := exists_interceptHull_feasible (rr := fun _ : Fin 1 => r)
    (fun _ => r_concave) (fun _ => r_cont) (fun _ => by rw [r0]) (k := 0) (a := 3 / 8)
    (by norm_num) (by norm_num) r_mono r_lin (q₀ := 1 / 3) (β := 3 / 2)
    ⟨by norm_num, by norm_num⟩ (by rw [intercept_third, r0]; norm_num)
    (by rw [r0, r_a]; norm_num) (by norm_num)
    (by rw [r_mid (by norm_num) (by norm_num)]; norm_num)
    (fun p _ => (receipt_le p).trans (by norm_num))
    (fun p _ => (receipt_le p).trans_lt (by norm_num))
    (by simp [r0])
  exact ⟨c, hc, hf⟩

#print axioms exists_interceptHull_feasible

end MathlibExtTest.GameTheory.MechanismDesign.HullRaiseReceipt
