/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.FiniteTriangularWitness
import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.CappedEqualRevenue
import Mathlib.Tactic.NormNum

/-! # Clients of the finite triangular witnesses

* Jin et al.'s four buyers with the unbounded buyer clipped at `16`: the clipped law is
  `TRI(∞)` pushed forward by `min 16`; the offers earn `16 / 17 · jinFourSPM`, not `jinFourSPM`;
  `2` times the anonymous reserve benchmark is below the sequential posted-price benchmark.
* The atom at `16`: the clipped distribution function jumps to `1` at `16`, while that of `TRI(∞)`
  is `16 / 17` there; the reserve `16` sells at the tie and earns `16 / 17`; reserves above `16`
  earn nothing, while for `TRI(∞)` the reserve `17` earns `17 / 18`.
* `TRI(4, 1/4)` with a point mass at `1`: the anonymous reserve benchmark is `1`, and the offers
  `(4, 1)` earn `7 / 4`.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open scoped ENNReal

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteTriangularWitnessClient

example : jinFourFiniteLaws 0 = triangularInfLaw.map (min 16) := jinFourFiniteLaws_zero

example :
    ENNReal.ofReal (16 / 17 * jinFourSPM) ≤ sequentialPostedPriceBenchmark jinFourFiniteLaws ∧
    2 * anonymousReserveBenchmark jinFourFiniteLaws <
      sequentialPostedPriceBenchmark jinFourFiniteLaws :=
  jinFourFinite_benchmark_gap

/-- Replacing `16 / 17` by `1` is wrong: the offers do not earn `jinFourSPM`. -/
example : sequentialPostedPriceRevenue jinFourFiniteLaws 1 jinFourFiniteTops ≠ jinFourSPM := by
  rw [jinFourFinite_offerRevenue]; norm_num [jinFourSPM]

/-- The clipped law has an atom of mass `1 / 17` at `16`; `TRI(∞)` has none. -/
example : (triLaw jinFourFiniteθ₀).real (Iic 16) = 1 ∧
    (triLaw jinFourFiniteθ₀).real (Iio 16) = 16 / 17 ∧
    triangularInfLaw.real (Iic 16) = 16 / 17 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [triLaw_real_Iic_eq _ (by norm_num), ite_eq_left (by norm_num [jinFourFiniteθ₀])]
  · rw [triLaw_real_Iio_eq _ (by norm_num), ite_eq_right (by norm_num [jinFourFiniteθ₀])]
    norm_num [jinFourFiniteθ₀]
  · rw [triangularInfLaw_real_Iic (by norm_num)]; norm_num

/-- The reserve `16` sells at the tie; the reserve `10` earns `10 / 11`; above `16` nothing. -/
example : ∫ b, reserveReceipt 16 b ∂Measure.pi jinFourFiniteLaws = 16 / 17 ∧
    ∫ b, reserveReceipt 10 b ∂Measure.pi jinFourFiniteLaws = 10 / 11 ∧
    ∫ b, reserveReceipt 17 b ∂Measure.pi jinFourFiniteLaws = 0 := by
  refine ⟨jinFourFinite_reserveRevenue_top, ?_,
    jinFourFinite_reserveRevenue_of_top_lt (by norm_num)⟩
  rw [jinFourFinite_reserveRevenue_of_lt_top (by norm_num) (by norm_num)]; norm_num

/-- Large-reserve control: without clipping, the reserve `17` still earns `17 / 18`. -/
example : ∫ b, reserveReceipt 17 b ∂Measure.pi jinFourLaws = 17 / 18 := by
  rw [integral_reserveReceipt_of_secondHighestBid_le jinFourLaws jinFour_price_le
    (by norm_num) (by norm_num), Fin.prod_univ_four]
  change (17 : ℝ) * (1 - triangularInfLaw.real (Iio 17) * (triLaw jinFourθ₁).real (Iio 17) *
    (triLaw jinFourθ₂).real (Iio 17) * (Measure.dirac (7231 / 10000 : ℝ)).real (Iio 17)) = _
  rw [triangularInfLaw_real_Iio (by norm_num), triLaw_real_Iio_eq _ (by norm_num),
    triLaw_real_Iio_eq _ (by norm_num), ite_eq_left (by norm_num [jinFourθ₁]),
    ite_eq_left (by norm_num [jinFourθ₂])]
  have hd : (Measure.dirac (7231 / 10000 : ℝ)).real (Iio 17) = 1 := by
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]; norm_num
  rw [hd]; norm_num

/-- `TRI(4, 1/4)` with a point mass at `1`. -/
example : anonymousReserveBenchmark (capTriLaws (N := 4) (by norm_num)) = 1 ∧
    sequentialPostedPriceRevenue (capTriLaws (N := 4) (by norm_num)) 1 ![4, 1] = 7 / 4 := by
  refine ⟨capTri_anonymousReserveBenchmark _, ?_⟩
  rw [capTri_offerRevenue]; norm_num

/-- Its top atom has mass `1 / 4`. -/
example : acceptProb (triLaw (capTriθ (N := 4) (by norm_num))) 4 = 1 / 4 := capTri_top_atom _

/-! ### The exact anonymous reserve benchmark of the clipped buyers -/

/-- Clipping at `16` keeps the benchmark of Jin et al.'s four buyers, and `v₃` still earns it. -/
example : anonymousReserveBenchmark jinFourFiniteLaws = anonymousReserveBenchmark jinFourLaws ∧
    anonymousReserveRevenue jinFourFiniteLaws (7231 / 10000) =
      anonymousReserveBenchmark jinFourFiniteLaws :=
  ⟨jinFourFinite_anonymousReserveBenchmark_eq, jinFourFinite_anonymousReserveBenchmark_eq_v₃.symm⟩

/-- The tie at `16`: clipped and unclipped buyers both earn `16 / 17` at the reserve `16`, strictly
below the benchmark. -/
example : anonymousReserveRevenue jinFourFiniteLaws 16 = ENNReal.ofReal (16 / 17) ∧
    anonymousReserveRevenue jinFourLaws 16 = ENNReal.ofReal (16 / 17) ∧
    anonymousReserveRevenue jinFourFiniteLaws 16 < anonymousReserveBenchmark jinFourFiniteLaws := by
  refine ⟨jinFourFinite_anonymousReserveRevenue_top, ?_,
    jinFourFinite_anonymousReserveRevenue_lt_of_top_le le_rfl⟩
  rw [jinFour_anonymousReserveRevenue_of_gt_top (by norm_num)]; norm_num

/-- Above `16` the revenues differ: the clipped buyers earn `0` at the reserve `17`, the unclipped
ones `17 / 18`; equality holds only up to `16`. -/
example : anonymousReserveRevenue jinFourFiniteLaws 17 = 0 ∧
    anonymousReserveRevenue jinFourLaws 17 = ENNReal.ofReal (17 / 18) ∧
    anonymousReserveRevenue jinFourLaws 17 ≠ 0 := by
  have h : anonymousReserveRevenue jinFourLaws 17 = ENNReal.ofReal (17 / 18) := by
    rw [jinFour_anonymousReserveRevenue_of_gt_top (by norm_num)]; norm_num
  refine ⟨jinFourFinite_anonymousReserveRevenue_of_top_lt (by norm_num), h, ?_⟩
  rw [h]; simp

/-- Equal benchmarks, not a unique maximizer: `v₁` earns strictly less than the benchmark. -/
example : anonymousReserveRevenue jinFourFiniteLaws (1157 / 625) <
    anonymousReserveBenchmark jinFourFiniteLaws := by
  rw [jinFourFinite_anonymousReserveRevenue_eq (by norm_num) (by norm_num),
    jinFourFinite_anonymousReserveBenchmark_eq]
  exact jinFour_anonymousReserveRevenue_lt_of_gt (by norm_num)

/-! ### `TRI(N, 1/N)` versus the capped equal-revenue law

Both laws below have top `4` with an atom of mass `1 / 4` there, and with a point mass at `1`
both give offers `2 - 1 / 4` and anonymous reserve benchmark `1` (`CappedEqualRevenue`). They
are different laws: `TRI(4, 1/4)` puts mass `3 / 7` below `1`, the capped equal-revenue law none. -/
example : acceptProb (triLaw (capTriθ (N := 4) (by norm_num))) 4 = 1 / 4 ∧
    (cappedEqualRevenueLaw 4).real {4} = 1 / 4 ∧
    (triLaw (capTriθ (N := 4) (by norm_num))).real (Iio 1) = 3 / 7 ∧
    (cappedEqualRevenueLaw 4).real (Iio 1) = 0 := by
  refine ⟨capTri_top_atom _, cappedEqualRevenueLaw_real_singleton (by norm_num), ?_,
    cappedEqualRevenueLaw_real_Iio_of_le_one (by norm_num) le_rfl⟩
  rw [triLaw_real_Iio_eq _ zero_le_one, ite_eq_right (by norm_num [capTriθ])]
  norm_num [capTriθ]

example : triLaw (capTriθ (N := 4) (by norm_num)) ≠ cappedEqualRevenueLaw 4 := by
  intro h
  have h1 : (triLaw (capTriθ (N := 4) (by norm_num))).real (Iio 1) = 3 / 7 := by
    rw [triLaw_real_Iio_eq _ zero_le_one, ite_eq_right (by norm_num [capTriθ])]
    norm_num [capTriθ]
  rw [h, cappedEqualRevenueLaw_real_Iio_of_le_one (by norm_num) le_rfl] at h1
  norm_num at h1

/-! ### Axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFourFinite_anonymousReserveBenchmark_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jinFourFinite_anonymousReserveBenchmark_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFourFinite_anonymousReserveRevenue_lt_of_top_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jinFourFinite_anonymousReserveRevenue_lt_of_top_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFourFinite_benchmark_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jinFourFinite_benchmark_gap

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.capTri_anonymousReserveBenchmark' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capTri_anonymousReserveBenchmark

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.map_min_triangularInfLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_min_triangularInfLaw

end MathlibExtTest.GameTheory.MechanismDesign.FiniteTriangularWitnessClient
