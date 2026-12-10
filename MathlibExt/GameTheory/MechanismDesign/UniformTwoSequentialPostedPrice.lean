/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceRevenue
public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.CappedEqualRevenue
public import MathlibExt.GameTheory.MechanismDesign.UniformTwoPostedPrice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Sequential posted prices versus the anonymous reserve for two uniform buyers

Two buyers have independent values uniform on `[0, 1]`; the profile law is the product of two
restrictions of Lebesgue measure to `[0, 1]`. The sequential posted-price mechanism
`sequentialPostedPrice σ p` fixes, before any report, an order `σ` of the two buyers and a price
`p i` for each buyer. The first buyer in the order is offered its price and buys when its report
is at least the price; otherwise the second buyer is offered its own price. Each buyer is offered
at most once, and neither the order nor the prices depend on the reports. The sequential
posted-price benchmark `sequentialPostedPriceBenchmark` is the supremum of the expected revenue
over both orders and all nonnegative price vectors. Mechanisms whose order or prices react to
reports, such as the second-price auction with a reserve, are not in this class.

* At every real price the uniform law gives `P(v < p) = c` and `P(v ≥ p) = 1 - c`, where
  `c = max 0 (min p 1)` (`uniformIcc_real_Iio`, `uniformIcc_real_Ici`). A price above `1` is
  never accepted, and a nonpositive price is always accepted.
* For every order and every nonnegative price vector the expected revenue is at most `25 / 64`
  (`uniformTwo_sequentialPostedPriceRevenue_le`). In the order that offers buyer `0` first, the
  revenue is `25 / 64` exactly when buyer `0` is offered `5 / 8` and buyer `1` is offered `1 / 2`
  (`uniformTwo_sequentialPostedPriceRevenue_eq_iff`). The bound comes from the identity
  `25 / 64 - (a (1 - a) + a b (1 - b)) = (a - 5 / 8) ^ 2 + a (b - 1 / 2) ^ 2`, with `a` and `b` the
  probabilities that the first and the second buyer refuse.
* So the sequential posted-price benchmark is exactly `25 / 64`
  (`uniformTwo_sequentialPostedPriceBenchmark`), and the anonymous reserve benchmark
  `anonymousReserveBenchmark` (the supremum over reserves `r ≥ 0` of the second-price auction
  with reserve `r`) is exactly `5 / 12`, attained at `r = 1 / 2`
  (`uniformTwo_anonymousReserveBenchmark`). Hence the anonymous reserve benchmark is strictly
  larger (`uniformTwo_sequentialPostedPriceBenchmark_lt_anonymousReserveBenchmark`).
* With the capped equal-revenue instance of `CappedEqualRevenue` at cap `4`, the strict
  inequality goes the other way. So neither benchmark dominates the other over independent
  probability laws for two buyers
  (`sequentialPostedPriceBenchmark_anonymousReserveBenchmark_incomparable`).
  These are comparisons of benchmarks, the best revenue of each family for given laws; the
  per-profile inequality between an anonymous reserve and the anonymous price at the same level
  is a different statement.

The two-uniform sequential calculation (the bound `25 / 64`, its maximizer and the comparison)
is exercise 2.4 of Unit 2 of the course *Simple versus optimal mechanisms*
([course notes](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/simple-versus-optimal-mechanisms/unit-02-benchmarks-as-mechanisms.md)); it is
not a result quoted from a paper. The reserve value `5 / 12` reuses `UniformTwoReserve`, and the
reverse instance is the existing capped equal-revenue instance of `CappedEqualRevenue`.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- Lebesgue measure on `[0, 1]` is a probability measure. -/
private theorem isProbabilityMeasure_unitIcc :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

attribute [local instance] isProbabilityMeasure_unitIcc

/-! ### The uniform law at a price -/

/-- **Refusal probability of a uniform buyer.** For a value `v` uniform on `[0, 1]` (Lebesgue
measure restricted to `[0, 1]`) and every real price `p`, `P(v < p) = max 0 (min p 1)`: a price
`p ≤ 0` is never refused and a price `p ≥ 1` is refused almost surely. -/
theorem uniformIcc_real_Iio (p : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iio p) = max 0 (min p 1) := by
  have hset : Iic p ∩ Icc (0 : ℝ) 1 = Icc 0 (min p 1) := by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
  rw [measureReal_def, measure_congr Iio_ae_eq_Iic, ← measureReal_def,
    measureReal_restrict_apply measurableSet_Iic, hset, Real.volume_real_Icc, sub_zero, max_comm]

/-- **Acceptance probability of a uniform buyer.** For a value `v` uniform on `[0, 1]` and every
real price `p`, `P(v ≥ p) = 1 - max 0 (min p 1)`; a value equal to the price accepts, and a price
above `1` is accepted with probability `0`. -/
theorem uniformIcc_real_Ici (p : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Ici p) = 1 - max 0 (min p 1) := by
  rw [← uniformIcc_real_Iio, ← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]

/-- For a nonnegative price, the expected payment of a single uniform buyer offered `p` is
`c (1 - c)` with `c = max 0 (min p 1)`: a price above `1` earns `0`. -/
private theorem mul_one_sub_clamp {p : ℝ} (hp : 0 ≤ p) :
    p * (1 - max 0 (min p 1)) = max 0 (min p 1) * (1 - max 0 (min p 1)) := by
  rcases le_or_gt p 1 with h1 | h1
  · rw [min_eq_left h1, max_eq_right hp]
  · rw [min_eq_right h1.le, max_eq_right zero_le_one]; ring

private theorem clamp_mem (p : ℝ) : max 0 (min p 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- The key identity: for refusal probabilities `a` and `b` of the first and the second buyer,
`25 / 64 - (a (1 - a) + a b (1 - b)) = (a - 5 / 8) ^ 2 + a (b - 1 / 2) ^ 2`. -/
private theorem twoStage_identity (a b : ℝ) :
    25 / 64 - (a * (1 - a) + a * (b * (1 - b))) = (a - 5 / 8) ^ 2 + a * (b - 1 / 2) ^ 2 := by
  ring

/-! ### Revenue in each order -/

local notation "νU" => fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)

/-- In an order offering buyer `i` before buyer `j`, the expected revenue is the two-stage value
`p i P(vᵢ ≥ p i) + p j P(vᵢ < p i) P(vⱼ ≥ p j)`. -/
private theorem uniformTwo_revenue_of_lt {σ : Equiv.Perm (Fin 2)} {i j : Fin 2} (hij : i ≠ j)
    (h : σ.symm i < σ.symm j) (p : Fin 2 → ℝ) :
    sequentialPostedPriceRevenue νU σ p =
      p i * (1 - max 0 (min (p i) 1)) +
        p j * ((1 - max 0 (min (p j) 1)) * max 0 (min (p i) 1)) := by
  rw [sequentialPostedPriceRevenue_eq]
  have hfi : Finset.univ.filter (fun k => σ.symm k < σ.symm i) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt]
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [le_of_lt]
  have hfj : Finset.univ.filter (fun k => σ.symm k < σ.symm j) = {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all
  have hsum : ∀ f : Fin 2 → ℝ, ∑ k, f k = f i + f j := by
    intro f
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_two, add_comm]
  rw [hsum, hfi, hfj, Finset.prod_empty, Finset.prod_singleton, uniformIcc_real_Ici,
    uniformIcc_real_Ici, uniformIcc_real_Iio, mul_one]

/-! ### The sequential posted-price benchmark -/

/-- **No sequential posted price earns more than `25 / 64`.** For two buyers with independent values
uniform on `[0, 1]` (the product of two copies of Lebesgue measure restricted to `[0, 1]`), every
order `σ` and every price vector `p ≥ 0` fixed before the values are drawn give expected revenue
at most `25 / 64`. Each buyer is offered its price at most once, stopping at the first acceptance;
a value equal to its price buys. Prices above the support `[0, 1]` are allowed and never accepted.
 The two-uniform calculation is part
of exercise 2.4 of Unit 2 of the course *Simple versus optimal mechanisms*
([course notes](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/simple-versus-optimal-mechanisms/unit-02-benchmarks-as-mechanisms.md)); the Lean
statement covers both orders and every nonnegative price vector. -/
theorem uniformTwo_sequentialPostedPriceRevenue_le (σ : Equiv.Perm (Fin 2)) {p : Fin 2 → ℝ}
    (hp : ∀ i, 0 ≤ p i) : sequentialPostedPriceRevenue νU σ p ≤ 25 / 64 := by
  have key : ∀ i j : Fin 2, i ≠ j → σ.symm i < σ.symm j →
      sequentialPostedPriceRevenue νU σ p ≤ 25 / 64 := by
    intro i j hij h
    rw [uniformTwo_revenue_of_lt hij h, mul_one_sub_clamp (hp i), ← mul_assoc,
      mul_one_sub_clamp (hp j)]
    have ha := clamp_mem (p i)
    have hid := twoStage_identity (max 0 (min (p i) 1)) (max 0 (min (p j) 1))
    nlinarith [sq_nonneg (max 0 (min (p i) 1) - 5 / 8),
      mul_nonneg ha.1 (sq_nonneg (max 0 (min (p j) 1) - 1 / 2))]
  rcases lt_or_gt_of_ne (σ.symm.injective.ne (show (0 : Fin 2) ≠ 1 by decide)) with h | h
  · exact key 0 1 (by decide) h
  · exact key 1 0 (by decide) h

/-- **The offers `5 / 8` then `1 / 2` earn `25 / 64`.** For two buyers with independent values
uniform on `[0, 1]` (the product of two copies of Lebesgue measure restricted to `[0, 1]`), offering
`5 / 8` to buyer `0` and then, if buyer `0` refuses, `1 / 2` to buyer `1` (index order; a value
equal to the price buys) earns `5 / 8 · 3 / 8 + 5 / 8 · 1 / 2 · 1 / 2 = 25 / 64`. These offers are
those of the worked solution to exercise 2.4 of Unit 2 of the course *Simple versus optimal
mechanisms* ([course notes](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/simple-versus-optimal-mechanisms/unit-02-benchmarks-as-mechanisms.md)).
-/
theorem uniformTwo_sequentialPostedPriceRevenue_offers :
    sequentialPostedPriceRevenue νU 1 ![5 / 8, 1 / 2] = 25 / 64 := by
  rw [uniformTwo_revenue_of_lt (i := 0) (j := 1) (by decide) (by decide)]
  norm_num

/-- **The maximizing offers in index order.** For two buyers with independent values uniform on
`[0, 1]` (the product of two copies of Lebesgue measure restricted to `[0, 1]`), in the order that
offers buyer `0` first, a price vector `p ≥ 0` earns exactly `25 / 64` if and only if `p 0 = 5 / 8`
and `p 1 = 1 / 2`. The maximizer is the one of the worked solution to exercise 2.4 of Unit 2 of the
course *Simple versus optimal mechanisms*
([course notes](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/simple-versus-optimal-mechanisms/unit-02-benchmarks-as-mechanisms.md)); uniqueness
is proved here. -/
theorem uniformTwo_sequentialPostedPriceRevenue_eq_iff {p : Fin 2 → ℝ} (hp : ∀ i, 0 ≤ p i) :
    sequentialPostedPriceRevenue νU 1 p = 25 / 64 ↔ p 0 = 5 / 8 ∧ p 1 = 1 / 2 := by
  rw [uniformTwo_revenue_of_lt (i := 0) (j := 1) (by decide) (by decide),
    mul_one_sub_clamp (hp 0), ← mul_assoc, mul_one_sub_clamp (hp 1)]
  set a := max 0 (min (p 0) 1) with ha_def
  set b := max 0 (min (p 1) 1) with hb_def
  have ha := clamp_mem (p 0)
  have hid := twoStage_identity a b
  constructor
  · intro h
    have h1 : (a - 5 / 8) ^ 2 + a * (b - 1 / 2) ^ 2 = 0 := by
      rw [← hid]; linarith
    have hsq := sq_nonneg (a - 5 / 8)
    have hab := mul_nonneg ha.1 (sq_nonneg (b - 1 / 2))
    have ha58 : a = 5 / 8 := by nlinarith
    have hb12 : (b - 1 / 2) ^ 2 = 0 := by
      rw [ha58] at h1; nlinarith [sq_nonneg (b - 1 / 2)]
    have hb : b = 1 / 2 := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp hb12]
    have clamp_eq : ∀ {q c : ℝ}, 0 ≤ q → c < 1 → max 0 (min q 1) = c → q = c := by
      intro q c hq hc h
      rcases le_or_gt q 1 with hq1 | hq1
      · rwa [min_eq_left hq1, max_eq_right hq] at h
      · rw [min_eq_right hq1.le, max_eq_right zero_le_one] at h; linarith
    exact ⟨clamp_eq (hp 0) (by norm_num) ha58, clamp_eq (hp 1) (by norm_num) hb⟩
  · rintro ⟨h0, h1⟩
    rw [ha_def, hb_def, h0, h1]
    norm_num

/-- **The sequential posted-price benchmark is `25 / 64` for two buyers with independent values
uniform on `[0, 1]` (the product of two copies of Lebesgue measure restricted to `[0, 1]`)**: the
supremum of expected revenue over both fixed orders and all nonnegative price vectors is attained
by offering `5 / 8` first and `1 / 2` only on refusal. Each buyer is offered its price at most
once, stopping at the first acceptance; equality with the price is acceptance. The value `25 / 64`
is the one computed in exercise 2.4 of Unit 2 of the course *Simple versus optimal
mechanisms* ([course notes](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/simple-versus-optimal-mechanisms/unit-02-benchmarks-as-mechanisms.md)).
-/
theorem uniformTwo_sequentialPostedPriceBenchmark :
    sequentialPostedPriceBenchmark νU = ENNReal.ofReal (25 / 64) := by
  refine le_antisymm (iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal
    (uniformTwo_sequentialPostedPriceRevenue_le x.1 hx.2)) ?_
  rw [← uniformTwo_sequentialPostedPriceRevenue_offers]
  have hp : ∀ i, 0 ≤ (![5 / 8, 1 / 2] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> norm_num
  exact (ofReal_sequentialPostedPriceRevenue_le_benchmarkAt _ 1 hp).trans
    (sequentialPostedPriceBenchmarkAt_le _ 1)

/-! ### The anonymous reserve benchmark -/

/-- **The anonymous reserve benchmark is `5 / 12` for two buyers with independent values uniform on
`[0, 1]` (the product of two copies of Lebesgue measure restricted to `[0, 1]`)**: the supremum over
reserves `r ≥ 0` of the expected revenue of the second-price auction with reserve `r` (a bid equal
to the reserve sells), attained at `r = 1 / 2` (`uniformTwoReserveRevenue_half`). This reuses the
existing reserve-revenue results of `UniformTwoReserve` (`uniformTwoReserveRevenue_half`,
`uniformTwoReserveRevenue_le`); only the passage to the extended benchmark is new here. -/
theorem uniformTwo_anonymousReserveBenchmark :
    anonymousReserveBenchmark νU = ENNReal.ofReal (5 / 12) := by
  have hAP : anonymousPricingBenchmark νU ≠ ⊤ :=
    ((anonymousPricingBenchmark_lt_top_iff _).mpr
      uniformTwo_anonymousRevenue_isGreatest.bddAbove).ne
  refine le_antisymm (iSup₂_le fun r hr => ?_) ?_
  · rw [← ofReal_integral_reserveReceipt _ hAP hr]
    exact ENNReal.ofReal_le_ofReal (uniformTwoReserveRevenue_le r)
  · rw [← uniformTwoReserveRevenue_half]
    exact ofReal_integral_reserveReceipt_le_benchmark _ (by norm_num)

/-- **The anonymous reserve beats every sequential posted price for two buyers with independent
values uniform on `[0, 1]` (the product of two copies of Lebesgue measure restricted to `[0, 1]`)**:
the sequential posted-price benchmark `25 / 64` is strictly below the anonymous reserve benchmark
`5 / 12`. This is the comparison asked for in exercise 2.4 of Unit 2 of the course *Simple versus
optimal mechanisms*
([course notes](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/simple-versus-optimal-mechanisms/unit-02-benchmarks-as-mechanisms.md)); the
sequential value is the new calculation here and the reserve value comes from `UniformTwoReserve`.
-/
theorem uniformTwo_sequentialPostedPriceBenchmark_lt_anonymousReserveBenchmark :
    sequentialPostedPriceBenchmark νU < anonymousReserveBenchmark νU := by
  rw [uniformTwo_sequentialPostedPriceBenchmark, uniformTwo_anonymousReserveBenchmark]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-! ### Neither benchmark dominates the other -/

/-- **Neither the sequential posted-price benchmark nor the anonymous reserve benchmark dominates
the other** over independent probability laws for two buyers. For two buyers with independent values
uniform on `[0, 1]` the anonymous reserve benchmark is strictly larger (`5 / 12 > 25 / 64`). For the
capped equal-revenue buyer with cap `4` together with an independent buyer of value `1`, the
sequential posted-price benchmark is strictly larger: at least `7 / 4`, against an anonymous reserve
benchmark of `1` (`cappedEqualRevenue_exact_benchmarks`). The two directions are the two parts of
exercise 2.4 of Unit 2 of the course *Simple versus optimal mechanisms*
([course notes](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/simple-versus-optimal-mechanisms/unit-02-benchmarks-as-mechanisms.md)). The second
direction is the existing capped equal-revenue instance of `CappedEqualRevenue` at cap `4`, not a
new calculation; the first is the two-uniform calculation of this file. -/
theorem sequentialPostedPriceBenchmark_anonymousReserveBenchmark_incomparable :
    (∃ μ : Fin 2 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧
        sequentialPostedPriceBenchmark μ < anonymousReserveBenchmark μ) ∧
      (∃ μ : Fin 2 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧
        anonymousReserveBenchmark μ < sequentialPostedPriceBenchmark μ) := by
  refine ⟨⟨νU, fun _ => inferInstance,
    uniformTwo_sequentialPostedPriceBenchmark_lt_anonymousReserveBenchmark⟩,
    ⟨cappedEqualRevenueLaws 4, fun _ => inferInstance, ?_⟩⟩
  obtain ⟨-, hAR, hSPM⟩ := cappedEqualRevenue_exact_benchmarks (H := 4) (by norm_num)
  rw [hAR]
  refine lt_of_lt_of_le ?_ hSPM
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
