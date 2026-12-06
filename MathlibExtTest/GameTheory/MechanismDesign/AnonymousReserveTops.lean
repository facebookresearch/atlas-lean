/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveTops
import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.TriangularInfLaw

/-! # Checks for the location of the best anonymous reserve

One triangular buyer `TRI(1, r = 1)` (top atom `1/2`): the best reserve is its top value `1`, which
earns `1/2`, because a reserve equal to the top still sells to the atom. Computing the sale
probability with the right-continuous CDF at the top would give `0` instead. Adding a buyer with
the shifted limit law `TRI(∞)`, the best revenue at the top is `3/4`, but reserves above every top
earn `r / (r + 1)`: the benchmark is `1` and no reserve attains it in this instance. The public law
`triangularInfLaw` is such a buyer: alone it earns `1/2` at the reserve `1` and `3/4` at the
reserve `3`, so its revenue is not constant, and next to `TRI(1, r = 1)` it earns `3/4` at the
reserve `1` and `2/3` at the reserve `2`. Two such buyers earn more than `1` at the reserve `3`.

A buyer with fixed value `2` pays `2` at the reserve `2` and nothing at any higher reserve. At the
right end of `[0, 2]`, `cdfOn` takes the strict tail `0`, not the CDF value `1`. At the top atom of
`TRI(1, r = 1)` on `[0, 1]` the two values are `1/2` and `1`. A left-end top is excluded. Two
buyers with fixed values `1` and `3` show that at the reserve `1` both tops satisfy the conclusion
of `exists_top_anonymousReserveRevenue_le`, the least top `1` and the top `3`, which earns more and
is the best reserve. At a level between `1` and `3` their CDFs are `1` and `0`, and the identity
`secondCDF_eq_one_of_single` gives probability zero for the second-highest bid exceeding it.

With one `TRI(∞)` buyer and revenue at most `1` at every top, the benchmark is `1`. Next to
`TRI(2, 1/4)` the top `2` earns exactly `1`, so it attains the benchmark; next to `TRI(1, r = 1)`
the top earns `3/4`, and a separate test shows that no reserve attains it.
-/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.ReserveBuyer

namespace MathlibExtTest.GameTheory.MechanismDesign.AnonymousReserveTops

/-- `TRI(1, r = 1)`: CDF `t / (t + 1)` on `[0, 1)` and an atom `1/2` at `1`. -/
noncomputable def tri11 : TriParam := ⟨1, 1, one_pos, one_pos⟩

lemma tri11_Iio_one : ((triLaw tri11) (Iio 1)).toReal = 1 / 2 := by
  rw [triLaw_Iio]; norm_num [tri11, triG]

/-! ### One buyer -/

lemma tops_one : reserveTops (fun _ : Fin 1 => tri tri11) = {1} := by
  ext v; simp [reserveTops, tops, tri11]

lemma law_one : ∀ i, (tri tri11).IsLaw ((fun _ : Fin 1 => triLaw tri11) i) := fun _ => rfl

theorem revenue_one_top : anonymousReserveRevenue (fun _ : Fin 1 => triLaw tri11) 1 = 1 / 2 := by
  rw [anonymousReserveRevenue_eq _ zero_le_one, ofReal_mul_pi_le_highestBid _ zero_le_one]
  simp only [Finset.univ_unique, Finset.prod_singleton, tri11_Iio_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) =>
    pi_lt_secondHighestBid_eq_zero_of_lt_tops (kind := fun _ : Fin 1 => tri tri11) law_one
      (fun i j _ hj => by simp at hj) (zero_le_one.trans ht.le)
      (by simpa [tops_one] using ht)]
  rw [MeasureTheory.lintegral_zero, add_zero]
  norm_num [ENNReal.ofReal_div_of_pos]

/-- Lemma 9 for one triangular buyer: the benchmark is `1/2`, attained at the top `1`. -/
theorem benchmark_one : anonymousReserveBenchmark (fun _ : Fin 1 => triLaw tri11) = 1 / 2 := by
  rw [anonymousReserveBenchmark_eq_iSup_tops law_one (fun _ => by simp)
    (by simp [tops_one]), tops_one]
  simp [revenue_one_top]

/-- Negative control: the right-continuous CDF at the top atom gives sale probability `0`, so the
naive revenue at the top would be `0`, not `1/2`. -/
example : (1 : ℝ) * (1 - ((triLaw tri11) (Iic 1)).toReal) = 0 ∧
    ENNReal.ofReal ((1 : ℝ) * (1 - ((triLaw tri11) (Iic 1)).toReal)) ≠
      anonymousReserveRevenue (fun _ : Fin 1 => triLaw tri11) 1 := by
  have h : ((triLaw tri11) (Iic 1)).toReal = 1 := by
    rw [triLaw_Iic, triCDFFun]; norm_num [tri11]
  refine ⟨by rw [h]; ring, ?_⟩
  rw [h, revenue_one_top]
  intro h0
  have := congrArg ENNReal.toReal h0
  norm_num at this

/-- Negative control: just above the top the buyer has left, and the revenue drops to `0`. -/
example : anonymousReserveRevenue (fun _ : Fin 1 => triLaw tri11) 2 = 0 :=
  anonymousReserveRevenue_eq_zero_of_lt_tops law_one (fun _ => by simp) zero_le_two
    (by norm_num [tops_one])

/-! ### A triangular buyer and an equal-revenue buyer -/

section EqualRevenue

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : equalRevenue.IsLaw ν)

/-- The two buyers. -/
noncomputable def twoLaws : Fin 2 → Measure ℝ := ![triLaw tri11, ν]

/-- Their kinds. -/
noncomputable def twoKinds : Fin 2 → ReserveBuyer := ![tri tri11, equalRevenue]

instance (i : Fin 2) : IsProbabilityMeasure (twoLaws ν i) := by
  fin_cases i <;> simp [twoLaws] <;> infer_instance

omit [IsProbabilityMeasure ν] in
include hν in
lemma two_law : ∀ i, (twoKinds i).IsLaw (twoLaws ν i) := by
  intro i; fin_cases i
  · rfl
  · exact hν

lemma tops_two : reserveTops twoKinds = {1} := by
  ext v; simp [reserveTops, tops, twoKinds, Fin.exists_fin_two, tri11]

lemma two_unique : ∀ j, twoKinds j = equalRevenue → j = 1 := by
  intro j hj; fin_cases j
  · simp [twoKinds] at hj
  · rfl

include hν in
theorem revenue_two_top : anonymousReserveRevenue (twoLaws ν) 1 = 3 / 4 := by
  rw [anonymousReserveRevenue_eq _ zero_le_one, ofReal_mul_pi_le_highestBid _ zero_le_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) =>
    pi_lt_secondHighestBid_eq_zero_of_lt_tops (two_law ν hν)
      (fun i j hi hj => (two_unique i hi).trans (two_unique j hj).symm)
      (zero_le_one.trans ht.le) (by simpa [tops_two] using ht)]
  rw [MeasureTheory.lintegral_zero, add_zero, Fin.prod_univ_two]
  have h1 : ((twoLaws ν 0) (Iio 1)).toReal = 1 / 2 := tri11_Iio_one
  have h2 : ((twoLaws ν 1) (Iio 1)).toReal = 1 / 2 := by
    have := (hν 1 zero_le_one).2; simp only [measureReal_def] at this
    change (ν (Iio 1)).toReal = 1 / 2
    rw [this]; norm_num
  rw [h1, h2]
  norm_num [ENNReal.ofReal_div_of_pos]

include hν in
/-- With an equal-revenue buyer the benchmark is `1`, the tail supremum, not `3/4`. -/
theorem benchmark_two : anonymousReserveBenchmark (twoLaws ν) = 1 := by
  rw [anonymousReserveBenchmark_eq_tops_max_one (two_law ν hν) (by simp [tops_two])
    (i₀ := 1) rfl two_unique, tops_two]
  simp only [Finset.mem_singleton, iSup_iSup_eq_left, revenue_two_top ν hν]
  exact sup_eq_right.2 (by rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num)

include hν in
/-- No reserve attains the benchmark. -/
theorem revenue_two_lt (r : ℝ) (hr : 0 ≤ r) :
    anonymousReserveRevenue (twoLaws ν) r < anonymousReserveBenchmark (twoLaws ν) := by
  rw [benchmark_two ν hν]
  by_cases h : r ≤ 1
  · obtain ⟨b, hb, -, hle⟩ := exists_top_anonymousReserveRevenue_le (two_law ν hν) hr
      ⟨1, by simp [tops_two], h⟩
    rw [tops_two, Finset.mem_singleton] at hb
    subst hb
    rw [revenue_two_top ν hν] at hle
    exact hle.trans_lt (by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num)
  · push Not at h
    rw [anonymousReserveRevenue_eq_of_lt_tops_of_unique (two_law ν hν) (i₀ := 1) rfl two_unique hr
      (by simpa [tops_two] using h)]
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos, div_lt_one (by linarith)]
    linarith

end EqualRevenue

/-! ### The public `TRI(∞)` law -/

/-- `triangularInfLaw` is a law of the kind `equalRevenue`. -/
theorem isLaw_triangularInfLaw : equalRevenue.IsLaw triangularInfLaw := fun _ ht =>
  ⟨triangularInfLaw_real_Iic ht, triangularInfLaw_real_Iio ht⟩

lemma tops_inf : reserveTops (fun _ : Fin 1 => equalRevenue) = ∅ := by
  ext v; simp [reserveTops, tops]

/-- Alone, `triangularInfLaw` earns `r / (r + 1)` at every reserve `r ≥ 0`. -/
theorem revenue_inf {r : ℝ} (hr : 0 ≤ r) :
    anonymousReserveRevenue (fun _ : Fin 1 => triangularInfLaw) r = ENNReal.ofReal (r / (r + 1)) :=
  anonymousReserveRevenue_eq_of_lt_tops_of_unique (kind := fun _ : Fin 1 => equalRevenue)
    (fun _ => isLaw_triangularInfLaw) (i₀ := 0) rfl (fun j _ => Subsingleton.elim j 0) hr
    (by simp [tops_inf])

/-- Two reserves: `1/2` at `1` and `3/4` at `3`. The revenue grows with the reserve and stays
below `1`, unlike the constant revenue `1` of the classical equal-revenue law. -/
example : anonymousReserveRevenue (fun _ : Fin 1 => triangularInfLaw) 1 = ENNReal.ofReal (1 / 2) ∧
    anonymousReserveRevenue (fun _ : Fin 1 => triangularInfLaw) 3 = ENNReal.ofReal (3 / 4) ∧
    anonymousReserveRevenue (fun _ : Fin 1 => triangularInfLaw) 1 <
      anonymousReserveRevenue (fun _ : Fin 1 => triangularInfLaw) 3 ∧
    anonymousReserveRevenue (fun _ : Fin 1 => triangularInfLaw) 3 < 1 := by
  rw [revenue_inf zero_le_one, revenue_inf (by norm_num)]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num
  · rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]; norm_num

/-- With `triangularInfLaw` alone the benchmark is `1`, the limit of `r / (r + 1)`. -/
example : anonymousReserveBenchmark (fun _ : Fin 1 => triangularInfLaw) = 1 := by
  rw [anonymousReserveBenchmark_eq_tops_max_one (kind := fun _ : Fin 1 => equalRevenue)
    (fun _ => isLaw_triangularInfLaw) (by simp [tops_inf]) (i₀ := 0) rfl
    (fun j _ => Subsingleton.elim j 0), tops_inf]
  simp

/-- Next to `TRI(1, r = 1)`: `3/4` at the top `1`, `2/3` at the reserve `2` above it, and the
benchmark `1`. -/
example : anonymousReserveRevenue (twoLaws triangularInfLaw) 1 = 3 / 4 ∧
    anonymousReserveRevenue (twoLaws triangularInfLaw) 2 = ENNReal.ofReal (2 / 3) ∧
    anonymousReserveBenchmark (twoLaws triangularInfLaw) = 1 := by
  refine ⟨revenue_two_top _ isLaw_triangularInfLaw, ?_, benchmark_two _ isLaw_triangularInfLaw⟩
  rw [anonymousReserveRevenue_eq_of_lt_tops_of_unique (two_law _ isLaw_triangularInfLaw) (i₀ := 1)
    rfl two_unique zero_le_two (by simp [tops_two])]
  norm_num

-- The above-top formula for one limiting buyer does not extend to two such buyers.
-- At reserve `3`, the reserve times the sale probability alone is `21/16 > 1`.
example : 1 < anonymousReserveRevenue (fun _ : Fin 2 => triangularInfLaw) 3 := by
  have h : (triangularInfLaw (Iio 3)).toReal = (3 / 4 : ℝ) := by
    have h3 := triangularInfLaw_real_Iio (t := 3) (by norm_num)
    norm_num [measureReal_def] at h3 ⊢
    exact h3
  rw [anonymousReserveRevenue_eq _ (by norm_num), ofReal_mul_pi_le_highestBid _ (by norm_num),
    Fin.prod_univ_two]
  refine lt_of_lt_of_le ?_ le_self_add
  rw [h, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num


-- The algebraic identity does not extend the probability claim to negative thresholds:
-- even with just one bidder the library's nonnegative second bid exceeds `-1` on every profile.
example : Measure.pi (fun _ : Fin 1 => Measure.dirac (2 : ℝ))
    {b | (-1 : ℝ) < secondHighestBid b} = 1 := by
  have hall : {b : Fin 1 → ℝ | (-1 : ℝ) < secondHighestBid b} = univ :=
    Set.eq_univ_of_forall fun b => lt_of_lt_of_le (by norm_num) (secondHighestBid_nonneg b)
  rw [hall, measure_univ]

/-! ### Fixed values -/

section Fixed

lemma point_two_law : ∀ i, (point 2).IsLaw ((fun _ : Fin 1 => Measure.dirac (2 : ℝ)) i) :=
  fun _ => ⟨zero_le_two, rfl⟩

lemma tops_point_two : reserveTops (fun _ : Fin 1 => point 2) = {2} := by
  ext v; simp [reserveTops, tops]

/-- At its reserve `2` the fixed buyer qualifies and pays `2`. -/
theorem revenue_point_two :
    anonymousReserveRevenue (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) 2 = 2 := by
  rw [anonymousReserveRevenue_eq _ zero_le_two, ofReal_mul_pi_le_highestBid _ zero_le_two,
    setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 2 < t) =>
      pi_lt_secondHighestBid_eq_zero_of_lt_tops (kind := fun _ : Fin 1 => point 2) point_two_law
        (fun i j _ hj => by simp at hj) (zero_le_two.trans ht.le)
        (by simpa [tops_point_two] using ht)]
  simp [Measure.dirac_apply' _ measurableSet_Iio]

/-- Strictly above its value the fixed buyer pays nothing. -/
example {r : ℝ} (hr : 2 < r) :
    anonymousReserveRevenue (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) r = 0 :=
  anonymousReserveRevenue_eq_zero_of_lt_tops point_two_law (fun _ => by simp)
    (zero_le_two.trans hr.le) (by simpa [tops_point_two] using hr)

example : anonymousReserveBenchmark (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) = 2 := by
  rw [anonymousReserveBenchmark_eq_iSup_tops point_two_law (fun _ => by simp)
    (by simp [tops_point_two]), tops_point_two]
  simp [revenue_point_two]

/-- At the right end of `[0, 2]` the contract uses the strict tail `P(V < 2) = 0`, while the CDF is
`P(V ≤ 2) = 1`. -/
example : (point 2).cdfOn 0 2 = 0 ∧ (Measure.dirac (2 : ℝ) (Iio 2)).toReal = (point 2).cdfOn 0 2 ∧
    (Measure.dirac (2 : ℝ) (Iic 2)).toReal = 1 :=
  ⟨by norm_num [cdfOn], (cdfOn_spec (k := point 2) ⟨zero_le_two, rfl⟩ le_rfl zero_lt_two
    (by simp [tops])).2.2.2.2.2, by simp [Measure.dirac_apply' _ measurableSet_Iic]⟩

/-- The same for the top atom of `TRI(1, r = 1)` at the right end of `[0, 1]`: `1/2` against `1`. -/
example : (tri tri11).cdfOn 0 1 = 1 / 2 ∧
    ((triLaw tri11) (Iio 1)).toReal = (tri tri11).cdfOn 0 1 ∧
    ((triLaw tri11) (Iic 1)).toReal = 1 := by
  refine ⟨by norm_num [cdfOn, tri11], (cdfOn_spec (k := tri tri11) rfl le_rfl zero_lt_one
    (by simp [tops, tri11])).2.2.2.2.2, ?_⟩
  rw [triLaw_Iic, triCDFFun]; norm_num [tri11]

/-- A top at the left end is outside the contract: on `[1, 2]` with a point mass at `1`, the
hypothesis fails and `cdfOn` misses the CDF inside the interval. -/
example : ¬ (∀ v ∈ (point 1).tops, v < 1 ∨ 2 ≤ v) ∧
    (point 1).cdfOn 1 (3 / 2) ≠ (Measure.dirac (1 : ℝ) (Iic (3 / 2))).toReal := by
  refine ⟨by norm_num [tops], ?_⟩
  rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem (by norm_num)]
  norm_num [cdfOn]

/-- Two buyers with fixed values `1` and `3`. -/
noncomputable def fixedLaws : Fin 2 → Measure ℝ := ![Measure.dirac 1, Measure.dirac 3]

/-- Their kinds. -/
def fixedKinds : Fin 2 → ReserveBuyer := ![point 1, point 3]

instance (i : Fin 2) : IsProbabilityMeasure (fixedLaws i) := by
  fin_cases i <;> simp [fixedLaws] <;> infer_instance

lemma fixed_law : ∀ i, (fixedKinds i).IsLaw (fixedLaws i) := by
  intro i; fin_cases i
  · exact ⟨zero_le_one, rfl⟩
  · exact ⟨by norm_num, rfl⟩

lemma tops_fixed : reserveTops fixedKinds = {1, 3} := by
  ext v; simp [reserveTops, tops, fixedKinds, Fin.exists_fin_two]

/-- At a level `t > 1` the second-highest bid `1` exceeds `t` with probability zero, from the
identity with the CDF of the first buyer equal to `1`; for `t < 3` the CDFs are `1` and `0`. -/
lemma pi_second_fixed {t : ℝ} (ht : 1 < t) :
    Measure.pi fixedLaws {b | t < secondHighestBid b} = 0 := by
  have hD := secondCDF_eq_one_of_single (fun i => (fixedLaws i (Iic t)).toReal) 1 fun j hj => by
    fin_cases j
    · simp [fixedLaws, Measure.dirac_apply' _ measurableSet_Iic, ht.le]
    · exact absurd rfl hj
  have h0 := toReal_pi_lt_secondHighestBid fixedLaws (zero_le_one.trans ht.le)
  rw [hD, sub_self] at h0
  exact (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top _ _)

/-- At a level in `(1, 3)` the two CDFs are `1` and `0`. -/
example : (fixedLaws 0 (Iic 2)).toReal = 1 ∧ (fixedLaws 1 (Iic 2)).toReal = 0 := by
  norm_num [fixedLaws, Measure.dirac_apply' _ measurableSet_Iic]

theorem revenue_fixed_one : anonymousReserveRevenue fixedLaws 1 = 1 := by
  rw [anonymousReserveRevenue_eq _ zero_le_one, ofReal_mul_pi_le_highestBid _ zero_le_one,
    setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) => pi_second_fixed ht]
  simp [Fin.prod_univ_two, fixedLaws, Measure.dirac_apply' _ measurableSet_Iio]

theorem revenue_fixed_three : anonymousReserveRevenue fixedLaws 3 = 3 := by
  rw [anonymousReserveRevenue_eq _ (by norm_num), ofReal_mul_pi_le_highestBid _ (by norm_num),
    setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 3 < t) =>
      pi_second_fixed (by linarith)]
  simp [Fin.prod_univ_two, fixedLaws, Measure.dirac_apply' _ measurableSet_Iio]

/-- At the reserve `1` both tops satisfy the conclusion of `exists_top_anonymousReserveRevenue_le`:
the least top `1`, and the top `3`, which earns more. -/
example : ((1 : ℝ) ∈ reserveTops fixedKinds ∧ (1 : ℝ) ≤ 1 ∧
      anonymousReserveRevenue fixedLaws 1 ≤ anonymousReserveRevenue fixedLaws 1) ∧
    ((3 : ℝ) ∈ reserveTops fixedKinds ∧ (1 : ℝ) ≤ 3 ∧
      anonymousReserveRevenue fixedLaws 1 ≤ anonymousReserveRevenue fixedLaws 3) ∧
    anonymousReserveRevenue fixedLaws 1 < anonymousReserveRevenue fixedLaws 3 := by
  rw [tops_fixed, revenue_fixed_one, revenue_fixed_three]
  norm_num

/-- The best reserve is the larger top `3`, not the least top. -/
theorem benchmark_fixed : anonymousReserveBenchmark fixedLaws = 3 := by
  rw [anonymousReserveBenchmark_eq_iSup_tops fixed_law
    (fun i => by fin_cases i <;> simp [fixedKinds]) (by norm_num [tops_fixed]), tops_fixed]
  rw [Finset.iSup_insert, Finset.iSup_singleton, revenue_fixed_one, revenue_fixed_three]
  norm_num

end Fixed

/-! ### One `TRI(∞)` buyer: the benchmark `1`, attained or not -/

/-- `TRI(2, 1/4)`: top `2` and scale `r = v q / (1 - q) = 2/3`. -/
noncomputable def tri2 : TriParam := ⟨2, 2 / 3, by norm_num, by norm_num⟩

/-- `TRI(∞)` next to `TRI(2, 1/4)`. -/
noncomputable def infTwoLaws : Fin 2 → Measure ℝ := ![triangularInfLaw, triLaw tri2]

/-- Their kinds. -/
noncomputable def infTwoKinds : Fin 2 → ReserveBuyer := ![equalRevenue, tri tri2]

instance (i : Fin 2) : IsProbabilityMeasure (infTwoLaws i) := by
  fin_cases i
  · change IsProbabilityMeasure triangularInfLaw; infer_instance
  · change IsProbabilityMeasure (triLaw tri2); infer_instance

theorem infTwo_isLaw : ∀ i, (infTwoKinds i).IsLaw (infTwoLaws i) := by
  intro i
  fin_cases i
  · exact isLaw_triangularInfLaw
  · rfl

theorem infTwo_tops : reserveTops infTwoKinds = {2} := by
  ext v
  simp [reserveTops, tops, infTwoKinds, Fin.exists_fin_two, tri2]

theorem infTwo_unique : ∀ j, infTwoKinds j = equalRevenue → j = 0 := by
  intro j hj
  fin_cases j
  · rfl
  · simp [infTwoKinds] at hj

-- The finite tops are nonnegative by `reserveTops_nonneg`, from the laws alone; here and for the
-- fixed values `1` and `3`.
example : ∀ v ∈ reserveTops infTwoKinds, 0 ≤ v := reserveTops_nonneg infTwo_isLaw

example : ∀ v ∈ reserveTops fixedKinds, 0 ≤ v := reserveTops_nonneg fixed_law

/-- The top `2` of `TRI(2, 1/4)` earns exactly `1` next to the `TRI(∞)` buyer: it sells with
probability `1 - (2/3)(3/4) = 1/2` at the price `2`, and the second bid never exceeds `2`. -/
theorem infTwo_revenue_top : anonymousReserveRevenue infTwoLaws 2 = 1 := by
  rw [anonymousReserveRevenue_eq _ (by norm_num), ofReal_mul_pi_le_highestBid _ (by norm_num),
    setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 2 < t) =>
      pi_lt_secondHighestBid_eq_zero_of_lt_tops infTwo_isLaw
        (fun i j hi hj => (infTwo_unique i hi).trans (infTwo_unique j hj).symm) (by linarith)
        (by simpa [infTwo_tops] using ht),
    MeasureTheory.lintegral_zero, add_zero, Fin.prod_univ_two]
  have h0 : ((infTwoLaws 0) (Iio 2)).toReal = 2 / 3 := by
    change (triangularInfLaw (Iio 2)).toReal = 2 / 3
    have := triangularInfLaw_real_Iio (t := 2) (by norm_num)
    simp only [measureReal_def] at this
    rw [this]; norm_num
  have h1 : ((infTwoLaws 1) (Iio 2)).toReal = 3 / 4 := by
    change ((triLaw tri2) (Iio 2)).toReal = 3 / 4
    rw [triLaw_Iio]; norm_num [tri2, triG]
  rw [h0, h1]
  norm_num

/-- Attained: with the top earning exactly `1`, the benchmark is `1`, the top attains it, and a
reserve above the top earns less. -/
example : anonymousReserveBenchmark infTwoLaws = 1 ∧
    anonymousReserveRevenue infTwoLaws 2 = anonymousReserveBenchmark infTwoLaws ∧
    anonymousReserveRevenue infTwoLaws 3 < 1 := by
  have hb : anonymousReserveBenchmark infTwoLaws = 1 :=
    anonymousReserveBenchmark_eq_one_of_tops_le_one infTwo_isLaw (i₀ := 0) rfl infTwo_unique
      fun v hv => by
        rw [infTwo_tops, Finset.mem_singleton] at hv
        rw [hv, infTwo_revenue_top]
  refine ⟨hb, by rw [hb, infTwo_revenue_top], ?_⟩
  exact anonymousReserveRevenue_lt_one_of_lt_tops infTwo_isLaw (i₀ := 0) rfl infTwo_unique
    (by norm_num) fun v hv => by
      rw [infTwo_tops, Finset.mem_singleton] at hv
      rw [hv]; norm_num

/-- Not attained: next to `TRI(1, r = 1)` the top earns `3/4 ≤ 1`, the same theorem gives the
benchmark `1`, and every reserve earns less. -/
example : anonymousReserveBenchmark (twoLaws triangularInfLaw) = 1 ∧
    ∀ r, 0 ≤ r → anonymousReserveRevenue (twoLaws triangularInfLaw) r < 1 := by
  have hb : anonymousReserveBenchmark (twoLaws triangularInfLaw) = 1 :=
    anonymousReserveBenchmark_eq_one_of_tops_le_one (two_law _ isLaw_triangularInfLaw) (i₀ := 1)
      rfl two_unique fun v hv => by
        rw [tops_two, Finset.mem_singleton] at hv
        rw [hv, revenue_two_top _ isLaw_triangularInfLaw,
          ENNReal.div_le_iff (by norm_num) (by norm_num)]
        norm_num
  refine ⟨hb, fun r hr => ?_⟩
  have := revenue_two_lt _ isLaw_triangularInfLaw r hr
  rwa [hb] at this

end MathlibExtTest.GameTheory.MechanismDesign.AnonymousReserveTops

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveRevenue_le_of_revenue_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anonymousReserveRevenue_le_of_revenue_monotone
/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveRevenue_le_of_no_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anonymousReserveRevenue_le_of_no_top
/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveBenchmark_eq_iSup_tops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anonymousReserveBenchmark_eq_iSup_tops
/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.exists_top_eq_anonymousReserveBenchmark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_top_eq_anonymousReserveBenchmark
/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveBenchmark_eq_tops_sup_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anonymousReserveBenchmark_eq_tops_sup_tail
/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveBenchmark_eq_tops_max_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anonymousReserveBenchmark_eq_tops_max_one
/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.reserveTops_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reserveTops_nonneg
/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveRevenue_lt_one_of_lt_tops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anonymousReserveRevenue_lt_one_of_lt_tops
/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveBenchmark_eq_one_of_tops_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anonymousReserveBenchmark_eq_one_of_tops_le_one
