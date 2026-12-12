/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SellQuantileLimit
import MathlibExt.GameTheory.MechanismDesign.EqualRevenueAnonymousPricing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Tests for locality and upper semicontinuity of selling probabilities

`r = min (2q) (1 - q)` (peak at `1/3`, monopoly price `2`) and its raise `s = min (3q) (1 - q)`
(peak at `1/4`, monopoly price `3`); `s ≥ r` on `[0, 1]` and `s = r` on `[1/3, 1]`.
* Locality at `p = 2`, where `r` sells with probability `1/3`: the value laws of `r` and `s` put the
  same mass `2/3` below `2`.
* Control: at `p = 5/2`, where `r` sells with probability `0 < 1/3`, `s` sells with probability
  `2/7`, so the hypothesis on the selling quantile cannot be dropped.
* Upper, not lower, semicontinuity: along prices `2 + 1/(n+1) → 2`, `r` sells with probability `0`
  while it sells `1/3` at `2`.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.SellQuantileLimit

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

private lemma le_s : ∀ q ∈ Icc (0 : ℝ) 1, t 2 1 q ≤ t 3 1 q := by
  intro q hq; simp only [t]; exact min_le_min (by nlinarith [hq.1]) le_rfl

private lemma eq_s : ∀ q ∈ Icc (1 / 3 : ℝ) 1, t 3 1 q = t 2 1 q := by
  intro q hq; simp only [t]
  rw [min_eq_right (by linarith [hq.1]), min_eq_right (by linarith [hq.1])]

private lemma sq_r_le {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    sellQuantile (t 2 1) p = 1 / (p + 1) := by
  rw [sellQuantile_of_linearTail (a := 1 / 3) (t_cont 2 1) (by norm_num [t]) (by norm_num)
    (by norm_num) (fun q hq => by simp only [t]; rw [min_eq_right (by linarith [hq.1]),
      min_eq_right (by norm_num)]; field_simp) (by norm_num [t]) hp
    (by norm_num [t]; linarith)]
  norm_num [t]
  field_simp

private lemma sq_r_gt {p : ℝ} (hp : 2 < p) : sellQuantile (t 2 1) p = 0 := by
  have : sellSet (t 2 1) p = {0} := by
    ext q
    simp only [sellSet, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hq, h⟩
      by_contra hne
      have hq0 : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hne)
      have := h.trans (min_le_left _ _)
      nlinarith
    · rintro rfl; exact ⟨⟨le_rfl, zero_le_one⟩, by norm_num [t]⟩
  rw [sellQuantile, this, csSup_singleton]

/-- Locality at `p = 2`. -/
example : (valueLaw (t 3 1)).real (Iio 2) = (valueLaw (t 2 1)).real (Iio 2) :=
  real_Iio_valueLaw_eq_of_eqOn_Icc (t_concave 2 1) (t_cont 2 1) (by norm_num [t]) (t_concave 3 1)
    (t_cont 3 1) le_s eq_s (by rw [sq_r_le two_pos le_rfl]; norm_num)

/-- The common mass below `2` is `2/3`. -/
example : (valueLaw (t 2 1)).real (Iio 2) = 2 / 3 := by
  rw [valueLaw_real_Iio (t_concave 2 1) (t_cont 2 1) (by norm_num [t]), sq_r_le two_pos le_rfl]
  norm_num

/-- Control: at `p = 5/2` the selling probabilities differ (`2/7` vs `0`). -/
example : sellQuantile (t 3 1) (5 / 2) = 2 / 7 ∧ sellQuantile (t 2 1) (5 / 2) = 0 := by
  refine ⟨?_, sq_r_gt (by norm_num)⟩
  rw [sellQuantile_of_linearTail (a := 1 / 4) (t_cont 3 1) (by norm_num [t]) (by norm_num)
    (by norm_num) (fun q hq => by simp only [t]; rw [min_eq_right (by linarith [hq.1]),
      min_eq_right (by norm_num)]; field_simp) (by norm_num [t]) (by norm_num)
    (by norm_num [t])]
  norm_num [t]

/-- Upper semicontinuity applied to the constant sequence of curves `r` and prices
`2 + 1/(n+1)`. -/
example : ∀ᶠ n : ℕ in atTop,
    sellQuantile (t 2 1) (2 + 1 / ((n : ℝ) + 1)) < sellQuantile (t 2 1) 2 + 1 / 10 := by
  refine eventually_sellQuantile_lt_add (t_cont 2 1) (by norm_num [t])
    (fun ε hε => Eventually.of_forall fun n q _ => by simpa using hε) ?_ (fun _ => by norm_num [t])
    (fun _ => t_cont 2 1) (by norm_num)
  have h2 := (tendsto_const_nhds (x := (2 : ℝ)) (f := atTop)).add
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h2

/-- No lower semicontinuity: at the prices `2 + 1/(n+1)` the curve `r` sells with probability `0`,
while at `2` it sells with probability `1/3`. -/
example : ∀ n : ℕ, sellQuantile (t 2 1) (2 + 1 / ((n : ℝ) + 1)) = 0 ∧
    sellQuantile (t 2 1) 2 = 1 / 3 := fun n =>
  ⟨sq_r_gt (lt_add_of_pos_right 2 (by positivity)), by rw [sq_r_le two_pos le_rfl]; norm_num⟩

#print axioms sellQuantile_eq_of_eqOn_Icc
#print axioms real_Iio_valueLaw_eq_of_eqOn_Icc
#print axioms eventually_sellQuantile_lt_add
#print axioms eventually_real_Iio_valueLaw_gt_sub

end MathlibExtTest.GameTheory.MechanismDesign.SellQuantileLimit
