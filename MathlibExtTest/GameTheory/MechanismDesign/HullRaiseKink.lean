/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.HullRaiseKink
import MathlibExt.GameTheory.MechanismDesign.EqualRevenueAnonymousPricing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Tests for the second bullet and the case split of Case I.1

One buyer with `r(q) = min (1/2 + q) (2 (1 - q))`: affine `1/2 + q` on `[0, 1/2]` (`b = 1/2`,
`m = 1`), a kink at `Q = 1/2` (right slope `-2 < 1`), the shape of Lemma 2 with `a = 1/2`.
The expected receipt is `F(p) = 2p/(p + 2)` on `(0, 2]` and `F(p) = p/(2(p - 1))` above `2`:
`F ≤ 1` on `(1, ∞)`, `F(2) = 1`, `F < 1` above `2`, and the right derivative of `F` at `β = 2` is
`-1/2 < 0`.
* The second bullet applies and gives a feasible raise.
* False edge: the right derivative at `2` is not `0`, so this instance is not critical in the
  sense of Definition 2 (`∂₊AP(β) = 0`).
* The case split applies; here its tail alternative also holds (`m = 1`).
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.HullRaiseKink

/-- `r(q) = min (1/2 + q) (2 (1 - q))`. -/
private noncomputable def r (q : ℝ) : ℝ := min (1 / 2 + q) (2 * (1 - q))

private lemma r_concave : ConcaveOn ℝ (Icc 0 1) r := by
  have h1 : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => (1 : ℝ) * q + 1 / 2) :=
    ((LinearMap.mulLeft ℝ (1 : ℝ)).concaveOn (convex_Icc 0 1)).add_const (1 / 2)
  have h2 : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => (-2 : ℝ) * q + 2) :=
    ((LinearMap.mulLeft ℝ (-2 : ℝ)).concaveOn (convex_Icc 0 1)).add_const 2
  refine (h1.inf h2).congr fun q _ => ?_
  change min (1 * q + 1 / 2) (-2 * q + 2) = min (1 / 2 + q) (2 * (1 - q))
  congr 1 <;> ring

private lemma r_cont : ContinuousOn r (Icc 0 1) := by unfold r; fun_prop
private lemma r0 : r 0 = 1 / 2 := by norm_num [r]
private lemma r_aff : ∀ q ∈ Icc (0 : ℝ) (1 / 2), r q = 1 / 2 + 1 * q := by
  intro q hq; simp only [r]; rw [min_eq_left (by linarith [hq.2])]; ring
private lemma r_tail {q : ℝ} (hq : 1 / 2 ≤ q) : r q = 2 * (1 - q) := by
  simp only [r]; rw [min_eq_right (by linarith)]
private lemma r_half : r (1 / 2) = 1 := by rw [r_tail le_rfl]; norm_num
private lemma r_mono : MonotoneOn r (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy; rw [r_aff x hx, r_aff y hy]; linarith
private lemma r_lin : ∀ q ∈ Icc (1 / 2 : ℝ) 1, r q = r (1 / 2) * (1 - q) / (1 - 1 / 2) := by
  intro q hq; rw [r_tail hq.1, r_half]; ring

private lemma r_kink : rightSlope r (1 / 2) = -2 := by
  have h0 : HasDerivWithinAt (fun x : ℝ => 2 * (1 - x)) (-2) (Ioi (1 / 2)) (1 / 2) := by
    have := ((hasDerivWithinAt_id (1 / 2 : ℝ) (Ioi (1 / 2))).const_sub 1).const_mul 2
    simpa using this
  have hd : HasDerivWithinAt r (-2) (Ioi (1 / 2)) (1 / 2) := by
    refine h0.congr_of_eventuallyEq ?_ (r_tail le_rfl)
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 / 2 < x)
    exact r_tail hx.le
  exact hd.derivWithin (uniqueDiffWithinAt_Ioi _)

private lemma sq_le {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) : sellQuantile r p = 2 / (p + 2) := by
  rw [sellQuantile_of_linearTail (a := 1 / 2) r_cont (by rw [r0]; norm_num) (by norm_num)
    (by norm_num) r_lin (by rw [r_half]; norm_num) hp (by rw [r_half]; linarith), r_half]
  field_simp; ring

private lemma sq_gt {p : ℝ} (hp : 2 < p) : sellQuantile r p = 1 / 2 / (p - 1) :=
  sellQuantile_eq_div_of_kink r_concave (Q := 1 / 2) ⟨by norm_num, by norm_num⟩ r_aff
    (by norm_num) (by norm_num) (by rw [r_kink]; norm_num) (by rw [r0]; norm_num) hp

private lemma F_eq (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) = p * sellQuantile r p := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_one,
    valueLaw_real_Iio r_concave r_cont (by rw [r0]; norm_num)]
  ring

private lemma F_le {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) = 2 * p / (p + 2) := by
  rw [F_eq, sq_le hp hp2]; field_simp

private lemma F_gt {p : ℝ} (hp : 2 < p) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) = p / (2 * (p - 1)) := by
  rw [F_eq, sq_gt hp]
  have : p - 1 ≠ 0 := by linarith
  field_simp

private lemma F_two : ∫ v, anonymousReceipt 2 v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) = 1 := by
  rw [F_le two_pos le_rfl]; norm_num

private lemma F_feas {p : ℝ} (hp : 1 < p) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) ≤ 1 := by
  rcases le_or_gt p 2 with h | h
  · rw [F_le (by linarith) h, div_le_one (by linarith)]; linarith
  · rw [F_gt h, div_le_one (by linarith)]; linarith

private lemma F_strict {p : ℝ} (hp : 2 < p) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => valueLaw r) < 1 := by
  rw [F_gt hp, div_lt_one (by linarith)]; linarith

private lemma F_deriv : HasDerivWithinAt
    (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => valueLaw r)) (-1 / 2)
    (Ioi 2) 2 := by
  have hg : HasDerivAt (fun p : ℝ => p / (2 * (p - 1))) (-1 / 2) 2 := by
    have h := (hasDerivAt_id (2 : ℝ)).div (((hasDerivAt_id (2 : ℝ)).sub_const 1).const_mul 2)
      (by norm_num)
    convert h using 1
    · funext p; simp [Pi.div_apply]
    · norm_num
  refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with p (hp : 2 < p)
    exact F_gt hp
  · rw [F_two]; norm_num

/-- **Second bullet** on the one-buyer instance. -/
example : ∃ c > r 0, ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi
    (fun i => valueLaw (Function.update (fun _ : Fin 1 => r) 0 (interceptHull r c) i)) ≤ 1 := by
  obtain ⟨c, hc, hf, -⟩ := exists_interceptHull_feasible_of_kink (rr := fun _ : Fin 1 => r)
    (fun _ => r_concave) (fun _ => r_cont) (fun _ => by rw [r0]; norm_num) (k := 0)
    (a := 1 / 2) (by norm_num) (by norm_num) r_mono r_lin (Q := 1 / 2) (b := 1 / 2) (m := 1)
    (β := 2) ⟨by norm_num, by norm_num⟩ r_aff (by norm_num) (by norm_num)
    (by rw [r_kink]; norm_num) (by rw [r0, r_half]; norm_num) one_lt_two (fun p hp => F_feas hp)
    F_two F_deriv (by norm_num) (fun p hp => F_strict hp)
    (by simp only [Finset.univ_unique, Finset.sum_singleton, r0]; norm_num)
  exact ⟨c, hc, hf⟩

/-- **False edge.** The right derivative of the receipt at `β = 2` is not `0`: the instance is not
critical in the sense of Definition 2. -/
example : ¬ HasDerivWithinAt
    (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => valueLaw r)) 0
    (Ioi 2) 2 := by
  intro h0
  have := (uniqueDiffWithinAt_Ioi (2 : ℝ)).eq_deriv _ h0 F_deriv
  norm_num at this

/-- **The case split** on the one-buyer instance; here the tail alternative holds as well. -/
example : (∃ c > r 0, ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi
      (fun i => valueLaw (Function.update (fun _ : Fin 1 => r) 0 (interceptHull r c) i)) ≤ 1) ∨
    ∃ m, ∀ p > 2, (valueLaw r).real (Iio p) = 1 - r 0 / (p - m) := by
  rcases exists_interceptHull_feasible_or_tail (rr := fun _ : Fin 1 => r) (fun _ => r_concave)
    (fun _ => r_cont) (fun _ => by rw [r0]; norm_num) (k := 0) (a := 1 / 2) (by norm_num)
    (by norm_num) r_mono r_lin (by rw [r0, r_half]; norm_num) one_lt_two
    (by rw [sq_le two_pos le_rfl]; norm_num) (fun p hp => F_feas hp) (fun p hp => F_strict hp)
    (by simp only [Finset.univ_unique, Finset.sum_singleton, r0]; norm_num) with ⟨c, hc, hf, -⟩ | h
  · exact Or.inl ⟨c, hc, hf⟩
  · exact Or.inr h

/-- The tail alternative, directly: `Pr[v < p] = 1 - (1/2)/(p - 1)` above `2`. -/
example : ∀ p > 2, (valueLaw r).real (Iio p) = 1 - r 0 / (p - 1) := fun p hp => by
  rw [valueLaw_real_Iio r_concave r_cont (by rw [r0]; norm_num), sq_gt hp, r0]

#print axioms exists_interceptHull_feasible_of_kink
#print axioms exists_interceptHull_feasible_or_tail
#print axioms interceptHull_eq_segment
#print axioms sellQuantile_eq_div_of_affine

end MathlibExtTest.GameTheory.MechanismDesign.HullRaiseKink
