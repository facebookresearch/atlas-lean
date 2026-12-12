/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.EqualRevenueAnonymousPricing
import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw
import MathlibExt.GameTheory.MechanismDesign.ChopFeasibility
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Tests for Lemma 9

* Two buyers with Lemma 2 curves `min (2q) (2 (1 - q))` (monopoly quantile `1/2`, monopoly price
  `2`) and `min (4q) ((4/3) (1 - q))` (monopoly quantile `1/4`, monopoly price `4`): the expected
  receipt is strictly increasing on `(0, 2]`, through
  `strictMonoOn_integral_anonymousReceipt_of_linearTail`; the left CDFs are `p/(p + 2)` and
  `p/(p + 4/3)` there.
* The source's mixed instance: a special buyer of scale `0` (the point mass at `0`) or `1` (the law
  of `1 - q`) with the first tent buyer, strictly increasing on `(0, 2]`; the scale-`1` special
  buyer alone, with no ordinary buyer.
* Cutoff, not monopoly price: `1 - q` at `a = 1/2` meets the hypotheses although `a` is not a
  maximizer; for `V ≤ 0` the interval is empty.
* Two triangular buyers with `(top, revenue parameter r) = (2, 2/9)` and `(3, 1/3)` (both top
  atoms have mass `1/10`), whose left CDFs are `p/(p + r)` up to
  their top value: the expected receipt is strictly increasing on `(0, 2]` but not on `(0, 3]`
  (control: the interval ends at the smallest top value).
* Scale zero: point masses at `0` and at `-1` have the same left CDF at every positive price, and
  with only scale-zero buyers the receipt is `0` at every positive price (control: some `cᵢ >
0` is needed).
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExtTest.GameTheory.MechanismDesign.EqualRevenueAnonymousPricing

/-! ### Lemma 2 curves -/

private lemma concave_affine (s t : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => s + t * q) :=
  ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq (by
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring)⟩

/-- The tent curve `min (m q) (k (1 - q))`. -/
private noncomputable def tent (m k : ℝ) (q : ℝ) : ℝ := min (m * q) (k * (1 - q))

private lemma tent_concave (m k : ℝ) : ConcaveOn ℝ (Icc 0 1) (tent m k) := by
  have h1 := concave_affine 0 m
  have h2 := concave_affine k (-k)
  have h := h1.inf h2
  refine h.congr fun q _ => ?_
  change min (0 + m * q) (k + -k * q) = min (m * q) (k * (1 - q))
  congr 1 <;> ring

private lemma tent_cont (m k : ℝ) : ContinuousOn (tent m k) (Icc 0 1) := by
  unfold tent; fun_prop

/-- The two buyers: `tent 2 2` (`a = 1/2`, `R = 1`) and `tent 4 (4/3)` (`a = 1/4`, `R = 1`). -/
private noncomputable abbrev rr (i : Fin 2) : ℝ → ℝ := ![tent 2 2, tent 4 (4 / 3)] i
private noncomputable abbrev aa (i : Fin 2) : ℝ := ![1 / 2, 1 / 4] i

private lemma rr_a (i : Fin 2) : rr i (aa i) = 1 := by
  fin_cases i <;> norm_num [rr, aa, tent]

private lemma rr_lin (i : Fin 2) :
    ∀ q ∈ Icc (aa i) 1, rr i q = rr i (aa i) * (1 - q) / (1 - aa i) := by
  intro q hq
  rw [rr_a]
  fin_cases i
  · simp only [rr, aa, tent, Fin.zero_eta, Matrix.cons_val_zero] at hq ⊢
    rw [min_eq_right (by linarith [hq.1])]; field_simp; ring
  · simp only [rr, aa, tent, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hq ⊢
    rw [min_eq_right (by linarith [hq.1])]; field_simp; ring

example : StrictMonoOn (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi fun i => valueLaw (rr i))
    (Ioc 0 2) :=
  strictMonoOn_integral_anonymousReceipt_of_linearTail (by norm_num)
    (fun i => by fin_cases i <;> exact tent_concave _ _)
    (fun i => by fin_cases i <;> exact tent_cont _ _)
    (fun i => by fin_cases i <;> norm_num [rr, tent])
    (fun i => by fin_cases i <;> norm_num [aa]) (fun i => by fin_cases i <;> norm_num [aa])
    rr_lin (fun i => by rw [rr_a]; norm_num)
    (fun i => by rw [rr_a]; fin_cases i <;> norm_num [aa])

/-- The left CDF of the first buyer at a price `p ∈ (0, 2]` is `p / (p + 2)`. -/
example {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) : (valueLaw (tent 2 2)).real (Iio p) = p / (p + 2) := by
  have h := real_Iio_valueLaw_of_linearTail (r := tent 2 2) (a := 1 / 2) (tent_concave 2 2)
    (tent_cont 2 2) (by norm_num [tent]) (by norm_num) (by norm_num) (rr_lin 0)
    (by norm_num [tent]) hp (by norm_num [tent]; linarith)
  rw [h]
  norm_num [tent]

/-! ### The source's mixed instance: a special buyer and an ordinary positive knot -/

/-- Special buyer of scale `0` (the point mass at `0`, mass `1` below every positive price) and the
tent buyer `min (2q) (2 (1 - q))`: strictly increasing on `(0, 2]`. -/
example : StrictMonoOn (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi
    (Fin.cons (Measure.dirac (0 : ℝ)) fun _ : Fin 1 => valueLaw (tent 2 2) :
      Fin 2 → Measure ℝ)) (Ioc 0 2) :=
  strictMonoOn_integral_anonymousReceipt_cons_of_linearTail (Measure.dirac 0) le_rfl
    (r := fun _ => tent 2 2) (a := fun _ => 1 / 2) (fun _ => tent_concave 2 2)
    (fun _ => tent_cont 2 2) (fun _ => by norm_num [tent]) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => rr_lin 0) (fun _ => by norm_num [tent]) (Or.inr one_pos)
    (fun _ => by norm_num [tent]) fun p hp => by
      rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio,
        Set.indicator_of_mem (show (0 : ℝ) ∈ Iio p from hp.1), add_zero, div_self hp.1.ne']
      simp

private lemma real_Iio_equalRevenue {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) :
    (valueLaw fun q => c * (1 - q)).real (Iio p) = p / (p + c) := by
  have hcc : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => c * (1 - q)) :=
    (concave_affine c (-c)).congr fun q _ => by ring
  have hct : ContinuousOn (fun q : ℝ => c * (1 - q)) (Icc 0 1) := by fun_prop
  rw [valueLaw_real_Iio hcc hct (by simpa using hc), sellQuantile_equalRevenue hc hp]
  have : p + c ≠ 0 := by linarith
  field_simp
  ring

/-- Special equal-revenue buyer of scale `1` (the law of `1 - q`) and the same tent buyer. -/
example : StrictMonoOn (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi
    (Fin.cons (valueLaw fun q => (1 : ℝ) * (1 - q)) fun _ : Fin 1 => valueLaw (tent 2 2) :
      Fin 2 → Measure ℝ)) (Ioc 0 2) :=
  strictMonoOn_integral_anonymousReceipt_cons_of_linearTail _ zero_le_one
    (r := fun _ => tent 2 2) (a := fun _ => 1 / 2) (fun _ => tent_concave 2 2)
    (fun _ => tent_cont 2 2) (fun _ => by norm_num [tent]) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => rr_lin 0) (fun _ => by norm_num [tent]) (Or.inl one_pos)
    (fun _ => by norm_num [tent]) fun _ hp => real_Iio_equalRevenue zero_le_one hp.1

/-- The special buyer alone, of positive scale `1`, with no ordinary buyer. -/
example : StrictMonoOn (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi
    (Fin.cons (valueLaw fun q => (1 : ℝ) * (1 - q)) fun i : Fin 0 => valueLaw i.elim0 :
      Fin 1 → Measure ℝ)) (Ioc 0 5) :=
  strictMonoOn_integral_anonymousReceipt_cons_of_linearTail _ zero_le_one
    (r := fun i => i.elim0) (a := fun i => i.elim0) (V := 5) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (Or.inl one_pos) (fun i => i.elim0) fun _ hp =>
      real_Iio_equalRevenue zero_le_one hp.1

/-! ### Cutoff price, not monopoly price -/

/-- `r(q) = 1 - q` with `a = 1/2` satisfies the linear-tail hypotheses with the positive knot
`r(1/2) = 1/2` and cutoff price `1`, but `a` does not maximize `r`: `r 0 = 1 > r (1/2)`. -/
example : (∀ q ∈ Icc (1 / 2 : ℝ) 1, (fun q : ℝ => 1 - q) q =
      (fun q : ℝ => 1 - q) (1 / 2) * (1 - q) / (1 - 1 / 2)) ∧
    (0 : ℝ) < (fun q : ℝ => 1 - q) (1 / 2) ∧
    (fun q : ℝ => 1 - q) (1 / 2) < (fun q : ℝ => 1 - q) 0 ∧
    sellQuantile (fun q : ℝ => 1 - q) 1 = 1 / 2 := by
  refine ⟨fun q _ => by ring, by norm_num, by norm_num, ?_⟩
  rw [sellQuantile_of_linearTail (r := fun q : ℝ => 1 - q) (a := 1 / 2) (by fun_prop)
    (by norm_num) (by norm_num) (by norm_num) (fun q _ => by ring) (by norm_num) one_pos
    (by norm_num)]
  norm_num

/-- For `V ≤ 0` the interval `(0, V]` is empty and monotonicity on it is vacuous. -/
example (f : ℝ → ℝ) : StrictMonoOn f (Ioc 0 (-1)) := by
  intro x hx
  exact absurd (hx.1.trans_le hx.2) (by norm_num)

/-- At cutoff zero the interval condition holds even for a point mass at one, which does not
put probability one below `1/2`. -/
example : (∀ p ∈ Ioc (0 : ℝ) 0, (Measure.dirac (1 : ℝ)).real (Iio p) = p / (p + 0)) ∧
    (Measure.dirac (1 : ℝ)).real (Iio (1 / 2 : ℝ)) = 0 := by
  constructor
  · intro p hp
    exact False.elim (not_lt_of_ge hp.2 hp.1)
  · rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (show (1 : ℝ) ∉ Iio (1 / 2 : ℝ) by norm_num)]
    simp

/-! ### Triangular buyers: Lemma 9 on `(0, 2]` -/

private noncomputable def θa : TriParam := ⟨2, 2 / 9, by norm_num, by norm_num⟩
private noncomputable def θb : TriParam := ⟨3, 1 / 3, by norm_num, by norm_num⟩
private noncomputable abbrev tri2 (i : Fin 2) : Measure ℝ := triLaw (![θa, θb] i)

private lemma tri_Iio (θ : TriParam) {p : ℝ} (hp : 0 < p) (hpv : p ≤ θ.v) :
    (triLaw θ).real (Iio p) = p / (p + θ.r) := by
  rw [measureReal_def, triLaw_Iio_toReal θ hp, ite_eq_left hpv]
  have := θ.r_pos
  field_simp

private lemma tri_Iio_above (θ : TriParam) {p : ℝ} (hp : 0 < p) (hpv : θ.v < p) :
    (triLaw θ).real (Iio p) = 1 := by
  rw [measureReal_def, triLaw_Iio_toReal θ hp, ite_eq_right (not_le.2 hpv)]
  norm_num

example : StrictMonoOn (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi tri2) (Ioc 0 2) :=
  strictMonoOn_integral_anonymousReceipt_of_real_Iio tri2 (c := ![2 / 9, 1 / 3])
    (fun i => by fin_cases i <;> norm_num) ⟨0, by norm_num⟩ fun i p hp => by
      fin_cases i
      · exact tri_Iio θa hp.1 hp.2
      · exact tri_Iio θb hp.1 (hp.2.trans (by norm_num [θb]))

/-- Control: past the smaller top value `2` the receipt drops, so the interval cannot be
`(0, 3]`. -/
example : ¬ StrictMonoOn (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi tri2) (Ioc 0 3) := by
  intro h
  have hlt := h ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (show (2 : ℝ) < 5 / 2 by norm_num)
  simp only [expectedAnonymousRevenue_eq, Fin.prod_univ_two] at hlt
  rw [show tri2 0 = triLaw θa from rfl, show tri2 1 = triLaw θb from rfl,
    tri_Iio θa (by norm_num) (by norm_num [θa]), tri_Iio θb (by norm_num) (by norm_num [θb]),
    tri_Iio_above θa (by norm_num) (by norm_num [θa]),
    tri_Iio θb (by norm_num) (by norm_num [θb])] at hlt
  norm_num [θa, θb] at hlt

/-! ### Scale zero -/

private lemma dirac_Iio {a p : ℝ} (ha : a ≤ 0) (hp : 0 < p) :
    (Measure.dirac a).real (Iio p) = 1 := by
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio,
    Set.indicator_of_mem (show a ∈ Iio p from lt_of_le_of_lt ha hp)]
  simp

/-- Point masses at `0` and `-1` have the same left CDF `1 = p/(p + 0)` at every positive price,
so the scale-zero condition does not determine the law. -/
example : (∀ p > (0 : ℝ), (Measure.dirac (0 : ℝ)).real (Iio p) = p / (p + 0)) ∧
    (∀ p > (0 : ℝ), (Measure.dirac (-1 : ℝ)).real (Iio p) = p / (p + 0)) ∧
    (Measure.dirac (0 : ℝ) ≠ Measure.dirac (-1 : ℝ)) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun h => ?_⟩
  · rw [dirac_Iio le_rfl hp, add_zero, div_self hp.ne']
  · rw [dirac_Iio (by norm_num) hp, add_zero, div_self hp.ne']
  · have := congrArg (fun m : Measure ℝ => m {0}) h
    simp [Measure.dirac_apply'] at this

-- The positive-price restriction matters: both zero bidders accept an offer of -1, but the
-- seller transfers one unit only once.
example : (∫ v, anonymousReceipt (-1) v ∂Measure.pi
    (fun _ : Fin 2 => Measure.dirac (0 : ℝ))) = -1 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two]
  have h : (Measure.dirac (0 : ℝ)).real (Iio (-1)) = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (show (0 : ℝ) ∉ Iio (-1) by norm_num)]
    simp
  rw [h]
  norm_num

/-- Control: with only scale-zero buyers the receipt is `0` at every positive price, so it is not
strictly increasing; Lemma 9 needs some `cᵢ > 0`. -/
example : ¬ StrictMonoOn (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi
    (fun _ : Fin 2 => Measure.dirac (0 : ℝ))) (Ioi 0) := by
  intro h
  have hlt := h (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by norm_num)
    (by norm_num)
  simp only [expectedAnonymousRevenue_eq, Fin.prod_univ_two, dirac_Iio le_rfl one_pos,
    dirac_Iio le_rfl two_pos] at hlt
  norm_num at hlt

/-! ### The closed-form receipt with a special buyer -/

private lemma tent21_lin :
    ∀ q ∈ Icc (1 / 3 : ℝ) 1, tent 2 1 q = tent 2 1 (1 / 3) * (1 - q) / (1 - 1 / 3) := by
  intro q hq
  simp only [tent]
  rw [min_eq_right (by linarith [hq.1]), min_eq_right (by norm_num)]
  ring

private lemma tent21_sell : sellQuantile (tent 2 1) 2 = 1 / 3 := by
  rw [sellQuantile_of_linearTail (tent_cont 2 1) (by norm_num [tent]) (by norm_num) (by norm_num)
    tent21_lin (by norm_num [tent]) two_pos (by norm_num [tent])]
  norm_num [tent]

/-- The special buyer of scale `1/2` (left CDF `2/(2 + 1/2)` at `2`) and the curve
`min (2q) (1 - q)` (sold with probability `1/3` at `2`) earn `2 (1 - (4/5)(2/3)) = 14/15`. -/
example : ∫ v, anonymousReceipt 2 v ∂Measure.pi
    (Fin.cons (valueLaw fun q => (1 / 2 : ℝ) * (1 - q)) fun _ : Fin 1 => valueLaw (tent 2 1) :
      Fin 2 → Measure ℝ) = 14 / 15 := by
  rw [integral_anonymousReceipt_cons_valueLaw _ _ (fun _ => tent_concave 2 1)
    (fun _ => tent_cont 2 1) (fun _ => by norm_num [tent]), Fin.prod_univ_one,
    real_Iio_equalRevenue (by norm_num) two_pos, tent21_sell]
  norm_num

/-- An atom of the special law at the price: with the point mass at `2`, nothing lies strictly
below `2`, so the receipt is `2`; the closed-CDF value `1` would give `2 (1 - 2/3) = 2/3`. -/
example : ∫ v, anonymousReceipt 2 v ∂Measure.pi
    (Fin.cons (Measure.dirac (2 : ℝ)) fun _ : Fin 1 => valueLaw (tent 2 1) :
      Fin 2 → Measure ℝ) = 2 := by
  rw [integral_anonymousReceipt_cons_valueLaw _ _ (fun _ => tent_concave 2 1)
    (fun _ => tent_cont 2 1) (fun _ => by norm_num [tent]), measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iio,
    Set.indicator_of_notMem (show (2 : ℝ) ∉ Iio 2 from lt_irrefl 2)]
  simp

#print axioms strictMonoOn_integral_anonymousReceipt_of_linearTail
#print axioms strictMonoOn_integral_anonymousReceipt_cons_of_linearTail
#print axioms strictMonoOn_integral_anonymousReceipt_of_real_Iio
#print axioms real_Iio_valueLaw_of_linearTail
#print axioms integral_anonymousReceipt_cons_valueLaw

end MathlibExtTest.GameTheory.MechanismDesign.EqualRevenueAnonymousPricing
