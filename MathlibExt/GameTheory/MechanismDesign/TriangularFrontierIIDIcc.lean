/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.TriangularFrontierIID
public import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveApprox
public import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveMonotone

/-! # Compact i.i.d. regular densities on `[a, b]`, `0 ≤ a`: the anonymous reserve is optimal

The buyers have marginal laws `iidLawIcc n g a b` (from `TriangularFrontierIID`) and joint law
`Measure.pi (iidLawIcc n g a b)`. The hypotheses are:
* `0 ≤ a < b`;
* `g` continuous on `[a, b]` and positive at every point of `[a, b]`, endpoints included;
* `∫_a^b g = 1`;
* the virtual value `φ = virtualValue g a b` nondecreasing on `[a, b]`.

`TriangularFrontierIID` supplies the general `[a, b]` tools used here. These are the carrier upper
bound `integral_sum_pay_le_optimalIcc_of_supportAdmissible`, the tie bridge
`anonymousReserveRevenue_eq_ofReal_reservePay_Icc` (valid under a density) and the null-tie fact
`ae_forall_mem_Icc_ne`. This file adds the reserve cutoff, the optimality of the cutoff reserve
auction on `[a, b]`, and the identifications of the benchmarks.

**The cutoff.**
* `IsReserveCutoff g a b hg1 r` means `r ∈ [a, b]`, with `φ ≤ 0` on `[a, r)` and `φ ≥ 0` on
  `(r, b]`.
* `exists_isReserveCutoff` proves that a cutoff exists. If `φ a ≥ 0`, `r = a` is a cutoff: the
  lowest type already has a nonnegative virtual value, as for the uniform law on `[1, 2]`.
  Otherwise there is a zero of `φ` in `(a, b]` by the intermediate value theorem, since
  `φ b = b > 0`. On a flat zero interval every point is a cutoff.

**Optimality of the cutoff reserve auction.**
* `sum_virtualValue_mul_le_reserveAlloc`: at a profile in `[a, b]^n` with no value equal to `r`,
  the strict-reserve allocation (the highest value strictly above `r`, least index on ties)
  maximizes `∑ φ(tᵢ) qᵢ` over feasible `q`. The proof compares values only. The winner need not be
  the winner of the virtual-score auction: on a plateau of `φ` the two allocations can differ while
  their virtual surpluses agree.
* `isGreatest_reserveRevenue_Icc`: the strict-reserve auction with a cutoff reserve is in
  `IsFeasibleBICIRIcc` (`isFeasibleBICIRIcc_reserve`), and its expected revenue is the greatest over
  that class. The proof goes through Myerson's identity on `[a, b]`, which subtracts the lowest-type
  interim utility. That utility is zero for the reserve auction, because a buyer of type `a` wins
  only above `r ≥ a`. Interim IR gives every mechanism of the class a nonnegative one.
* `integral_sum_reservePay_eq_optimalIcc`: this revenue equals that of the virtual-score auction
  of `isGreatest_optimalRevenueIcc`.

**Identifications** (`n ≥ 1` wherever the anonymous reserve appears).
* `anonymousReserveBenchmark_eq_ofReal_optimalIcc` and
  `anonymousReserveRevenue_cutoff_eq_benchmark`: the ties-buy benchmark is `ofReal` of the density
  optimum and is attained at every cutoff.
* `optimalIcc_mem_optimalSupportRevenueSet`, `isGreatest_optimalSupportRevenueSet_Icc` and
  `optimalSupportRevenue_iidLawIcc_eq`: the density optimum is the greatest element of the carrier
  revenue set, so it equals `optimalSupportRevenue`.
* `anonymousReserveBenchmark_eq_ofReal_optimalSupportRevenue_Icc`: hence the benchmark is `ofReal`
  of `optimalSupportRevenue`.
* `anonymousReserveBenchmark_pos_Icc` and `optimalSupportRevenue_div_ar_Icc`: for `0 < a` the
  benchmark is positive and the ratio is `1`. Every value is at least `a`, so the reserve `a` always
  sells, at a price of at least `a`; with several buyers it can earn more than `a`. The
zero-lower-endpoint result of
  `TriangularFrontierIID` gives the other case. The theorem
`optimalSupportRevenue_div_ar_Icc_of_nonneg`
  combines them without requiring `a > 0`.

Laws with atoms or unbounded support, and densities vanishing at an endpoint, are not covered.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.TriangularFrontier

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
open MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

variable {n : ℕ} {g : ℝ → ℝ} {a b : ℝ}

/-- **A cutoff reserve**: `r ∈ [a, b]`, the virtual value is nonpositive on `[a, r)` and nonnegative
on `(r, b]`. -/
def IsReserveCutoff (g : ℝ → ℝ) (a b : ℝ) (hg1 : ∫ t in a..b, g t = 1) (r : ℝ) : Prop :=
  r ∈ Icc a b ∧ (∀ t ∈ Icc a b, t < r → virtualValue g a b hg1 t ≤ 0) ∧
    ∀ t ∈ Icc a b, r < t → 0 ≤ virtualValue g a b hg1 t

/-- Let the independent buyers share a density `g` on `[a, b]`, with `0 ≤ a < b`, continuous and
positive everywhere on that closed interval and of mass one. Suppose the virtual value is
nondecreasing on `[a, b]`. Then some `r ∈ [a, b]` has virtual value nonpositive below `r`
and nonnegative above it. If the virtual value at `a` is nonnegative, `a` is one such cutoff.
Otherwise one may use a zero of the virtual value in `(a, b)`. Uniqueness is not asserted. -/
theorem exists_isReserveCutoff (ha : 0 ≤ a) (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hgpos : ∀ t ∈ Icc a b, 0 < g t) (hg1 : ∫ t in a..b, g t = 1)
    (hreg : MonotoneOn (virtualValue g a b hg1) (Icc a b)) :
    ∃ r, IsReserveCutoff g a b hg1 r := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  by_cases h0 : 0 ≤ virtualValue g a b hg1 a
  · exact ⟨a, haI, fun t ht hta => absurd ht.1 (not_le.2 hta),
      fun t ht _ => h0.trans (hreg haI ht ht.1)⟩
  · push Not at h0
    have hb : virtualValue g a b hg1 b = b := PersonalizedReserve.virtualValue_right hg1
    have hzero : (0 : ℝ) ∈ Icc (virtualValue g a b hg1 a) (virtualValue g a b hg1 b) :=
      ⟨h0.le, by rw [hb]; linarith⟩
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hab.le
      (PersonalizedReserve.continuousOn_virtualValue hab hgc hgpos hg1) hzero
    exact ⟨r, hr, fun t ht htr => hr0 ▸ hreg ht hr htr.le,
      fun t ht hrt => hr0 ▸ hreg hr ht hrt.le⟩

/-- **Pointwise virtual-surplus maximization by the reserve allocation.** For a nondecreasing
virtual value on `[a, b]`, a cutoff `r`, and a profile in `[a, b]^n` with no value equal to `r`: the
strict-reserve allocation maximizes `∑ φ(tᵢ) qᵢ` over feasible `q`. -/
theorem sum_virtualValue_mul_le_reserveAlloc {hg1 : ∫ t in a..b, g t = 1}
    (hreg : MonotoneOn (virtualValue g a b hg1) (Icc a b)) {r : ℝ}
    (hcut : IsReserveCutoff g a b hg1 r) {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Icc a b)
    (hne : ∀ i, t i ≠ r) {q : Fin n → ℝ} (hq : q ∈ feasibleSet (Fin n)) :
    ∑ i, virtualValue g a b hg1 (t i) * q i ≤
      ∑ i, virtualValue g a b hg1 (t i) * reserveAlloc r t i := by
  obtain ⟨hq0, hq1⟩ := hq
  by_cases hw : ∃ k, IsScoreWinner (fun j => reserveScore r j (t j)) k
  · obtain ⟨k, hk⟩ := hw
    have hrk : r < t k := by have := hk.1; simp only [reserveScore] at this; linarith
    have hmax : ∀ j, t j ≤ t k := fun j => by
      have := hk.2.1 j; simp only [reserveScore] at this; linarith
    have hφk : 0 ≤ virtualValue g a b hg1 (t k) := hcut.2.2 _ (ht k) hrk
    have hsum : ∑ i, virtualValue g a b hg1 (t i) * reserveAlloc r t i =
        virtualValue g a b hg1 (t k) := by
      rw [Finset.sum_eq_single k]
      · rw [reserveAlloc, scoreAlloc, scoreWinAlloc_of_isScoreWinner hk, mul_one]
      · intro j _ hjk
        rw [reserveAlloc, scoreAlloc,
          scoreWinAlloc_of_not_isScoreWinner fun hj => hjk (hj.unique hk), mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hsum]
    calc ∑ i, virtualValue g a b hg1 (t i) * q i
        ≤ ∑ i, virtualValue g a b hg1 (t k) * q i :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hreg (ht i) (ht k) (hmax i)) (hq0 i)
      _ = virtualValue g a b hg1 (t k) * ∑ i, q i := by rw [Finset.mul_sum]
      _ ≤ virtualValue g a b hg1 (t k) * 1 := mul_le_mul_of_nonneg_left hq1 hφk
      _ = virtualValue g a b hg1 (t k) := mul_one _
  · push Not at hw
    have hzero : ∀ i, reserveAlloc r t i = 0 := fun i => by
      rw [reserveAlloc, scoreAlloc, scoreWinAlloc_of_not_isScoreWinner (hw i)]
    have hle : ∀ i, t i < r := fun i => by
      by_contra hc
      push Not at hc
      obtain ⟨k, hk⟩ := exists_isScoreWinner (s := fun j => reserveScore r j (t j))
        ⟨i, by simp only [reserveScore]; linarith [lt_of_le_of_ne hc (hne i).symm]⟩
      exact hw k hk
    simp only [hzero, mul_zero, Finset.sum_const_zero]
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (hcut.2.1 _ (ht i) (hle i)) (hq0 i)

private theorem isProbabilityMeasure_iidLawIcc (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hgpos : ∀ t ∈ Icc a b, 0 < g t) (hg1 : ∫ t in a..b, g t = 1) (i : Fin n) :
    IsProbabilityMeasure (iidLawIcc n g a b i) :=
  isProbabilityMeasure_valueLaw hab hgc hgpos hg1

/-- **The cutoff reserve auction is optimal on `[a, b]`.** For `0 ≤ a < b`, `g` continuous on
`[a, b]` and positive at every point of `[a, b]`, `∫_a^b g = 1`, a nondecreasing virtual value and a
cutoff `r`: no mechanism in `IsFeasibleBICIRIcc` earns more expected revenue. -/
theorem integral_sum_pay_le_reservePay_Icc (ha : 0 ≤ a) (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hgpos : ∀ t ∈ Icc a b, 0 < g t)
    (hg1 : ∫ t in a..b, g t = 1) (hreg : MonotoneOn (virtualValue g a b hg1) (Icc a b))
    {r : ℝ} (hcut : IsReserveCutoff g a b hg1 r) {p x : (Fin n → ℝ) → Fin n → ℝ}
    (hadm : IsFeasibleBICIRIcc (fun _ : Fin n => g) (fun _ => a) (fun _ => b) p x) :
    ∫ t, ∑ i, x t i ∂Measure.pi (iidLawIcc n g a b) ≤
      ∫ t, ∑ i, reservePay r t i ∂Measure.pi (iidLawIcc n g a b) :=
  integral_sum_pay_le_scorePay_Icc (σ := reserveScore r) (measurable_reserveScore r)
    (monotone_reserveScore r) (fun _ => ha)
    (fun _ z _ hz => by simp only [reserveScore]; linarith [hcut.1.1])
    (fun _ => hab) (fun _ => hgc) (fun _ => hgpos) (fun _ => hg1)
    (by
      filter_upwards [ae_forall_mem_Icc_ne (n := n) hab hgc hgpos hg1 r] with t ht q hq
      exact sum_virtualValue_mul_le_reserveAlloc hreg hcut (fun i => (ht i).1)
        (fun i => (ht i).2) hq) hadm

/-- Let the independent buyers share a density `g` on `[a, b]`, with `0 ≤ a < b`, continuous and
positive everywhere on that closed interval and of mass one. Suppose the virtual value is
nondecreasing on `[a, b]`. For any cutoff `r` in that interval, the strict-reserve auction
belongs to
`IsFeasibleBICIRIcc` and its expected signed total payment is the greatest over that class.
The cutoff separates nonpositive from nonnegative virtual values; ties in virtual value need not
identify a unique allocation. -/
theorem isGreatest_reserveRevenue_Icc (ha : 0 ≤ a) (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hgpos : ∀ t ∈ Icc a b, 0 < g t)
    (hg1 : ∫ t in a..b, g t = 1) (hreg : MonotoneOn (virtualValue g a b hg1) (Icc a b))
    {r : ℝ} (hcut : IsReserveCutoff g a b hg1 r) :
    IsGreatest {R | ∃ p x,
        IsFeasibleBICIRIcc (fun _ : Fin n => g) (fun _ => a) (fun _ => b) p x ∧
        R = ∫ t, ∑ i, x t i ∂Measure.pi (iidLawIcc n g a b)}
      (∫ t, ∑ i, reservePay r t i ∂Measure.pi (iidLawIcc n g a b)) :=
  ⟨⟨reserveAlloc r, reservePay r, isFeasibleBICIRIcc_reserve ha hab hgc hgpos hg1 r, rfl⟩,
    by
      rintro R ⟨p, x, hadm, rfl⟩
      exact integral_sum_pay_le_reservePay_Icc ha hab hgc hgpos hg1 hreg hcut hadm⟩

/-- Let the independent buyers share a density `g` on `[a, b]`, with `0 ≤ a < b`, continuous and
positive everywhere on that closed interval and of mass one. Suppose the virtual value is
nondecreasing on `[a, b]`. At any cutoff `r`, the expected total payment of the strict-reserve
auction equals
that of the virtual-score auction `optimalPayIcc` under the product law. Equality of expected
payments does not assert equality of the pointwise winners. -/
theorem integral_sum_reservePay_eq_optimalIcc (ha : 0 ≤ a) (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hgpos : ∀ t ∈ Icc a b, 0 < g t)
    (hg1 : ∫ t in a..b, g t = 1) (hreg : MonotoneOn (virtualValue g a b hg1) (Icc a b))
    {r : ℝ} (hcut : IsReserveCutoff g a b hg1 r) :
    ∫ t, ∑ i, reservePay r t i ∂Measure.pi (iidLawIcc n g a b) =
      ∫ t, ∑ i, optimalPayIcc (fun _ : Fin n => g) (fun _ => a) (fun _ => b) (fun _ => hg1) t i
        ∂Measure.pi (iidLawIcc n g a b) :=
  (isGreatest_reserveRevenue_Icc ha hab hgc hgpos hg1 hreg hcut).unique
    (isGreatest_optimalRevenueIcc (fun _ => ha) (fun _ => hab) (fun _ => hgc) (fun _ => hgpos)
      (fun _ => hreg))

/-- **The anonymous-reserve benchmark is the density optimum on `[a, b]`.** For `n ≥ 1`,
`0 ≤ a < b`, `g` continuous on `[a, b]` and positive at every point of `[a, b]`, `∫_a^b g = 1`, and
a nondecreasing virtual value: `AR = ENNReal.ofReal (∫ ∑ optimalPayIcc)`. -/
theorem anonymousReserveBenchmark_eq_ofReal_optimalIcc [Nonempty (Fin n)] (ha : 0 ≤ a)
    (hab : a < b) (hgc : ContinuousOn g (Icc a b)) (hgpos : ∀ t ∈ Icc a b, 0 < g t)
    (hg1 : ∫ t in a..b, g t = 1) (hreg : MonotoneOn (virtualValue g a b hg1) (Icc a b)) :
    anonymousReserveBenchmark (iidLawIcc n g a b) =
      ENNReal.ofReal (∫ t, ∑ i, optimalPayIcc (fun _ : Fin n => g) (fun _ => a) (fun _ => b)
        (fun _ => hg1) t i ∂Measure.pi (iidLawIcc n g a b)) := by
  obtain ⟨r, hcut⟩ := exists_isReserveCutoff ha hab hgc hgpos hg1 hreg
  refine le_antisymm (iSup₂_le fun r' (hr' : 0 ≤ r') => ?_) ?_
  · rw [anonymousReserveRevenue_eq_ofReal_reservePay_Icc ha hab hgc hgpos hg1 hr']
    exact ENNReal.ofReal_le_ofReal (integral_sum_pay_le_optimalIcc (fun _ => ha) (fun _ => hab)
      (fun _ => hgc) (fun _ => hgpos) (fun _ => hreg)
      (isFeasibleBICIRIcc_reserve ha hab hgc hgpos hg1 r'))
  · rw [← integral_sum_reservePay_eq_optimalIcc ha hab hgc hgpos hg1 hreg hcut,
      ← anonymousReserveRevenue_eq_ofReal_reservePay_Icc ha hab hgc hgpos hg1
        (ha.trans hcut.1.1)]
    exact anonymousReserveRevenue_le_benchmark _ (ha.trans hcut.1.1)

/-- Let the independent buyers share a density `g` on `[a, b]`, with `0 ≤ a < b`, continuous and
positive everywhere on that closed interval and of mass one. Suppose the virtual value is
nondecreasing on `[a, b]`. With at least one buyer, every cutoff `r` attains the inclusive
anonymous-reserve
benchmark. A value equal to the fixed reserve has probability zero under these density laws. -/
theorem anonymousReserveRevenue_cutoff_eq_benchmark [Nonempty (Fin n)] (ha : 0 ≤ a)
    (hab : a < b) (hgc : ContinuousOn g (Icc a b)) (hgpos : ∀ t ∈ Icc a b, 0 < g t)
    (hg1 : ∫ t in a..b, g t = 1) (hreg : MonotoneOn (virtualValue g a b hg1) (Icc a b))
    {r : ℝ} (hcut : IsReserveCutoff g a b hg1 r) :
    anonymousReserveRevenue (iidLawIcc n g a b) r =
      anonymousReserveBenchmark (iidLawIcc n g a b) := by
  rw [anonymousReserveBenchmark_eq_ofReal_optimalIcc ha hab hgc hgpos hg1 hreg,
    anonymousReserveRevenue_eq_ofReal_reservePay_Icc ha hab hgc hgpos hg1 (ha.trans hcut.1.1),
    integral_sum_reservePay_eq_optimalIcc ha hab hgc hgpos hg1 hreg hcut]

/-- For `0 ≤ a < b`, `g` continuous on `[a, b]` and positive at every point of `[a, b]`,
`∫_a^b g = 1`, and a nondecreasing virtual value: the density optimum belongs to
`optimalSupportRevenueSet`, realized by the cutoff reserve auction on the carriers `[a, b]`. -/
theorem optimalIcc_mem_optimalSupportRevenueSet (ha : 0 ≤ a) (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hgpos : ∀ t ∈ Icc a b, 0 < g t)
    (hg1 : ∫ t in a..b, g t = 1) (hreg : MonotoneOn (virtualValue g a b hg1) (Icc a b)) :
    ∫ t, ∑ i, optimalPayIcc (fun _ : Fin n => g) (fun _ => a) (fun _ => b) (fun _ => hg1) t i
        ∂Measure.pi (iidLawIcc n g a b) ∈ optimalSupportRevenueSet (iidLawIcc n g a b) := by
  obtain ⟨r, hcut⟩ := exists_isReserveCutoff ha hab hgc hgpos hg1 hreg
  exact ⟨fun _ => Icc a b, reserveAlloc r, reservePay r,
    isSupportAdmissible_of_isFeasibleBICIRIcc (isFeasibleBICIRIcc_reserve ha hab hgc hgpos hg1 r),
    integral_sum_reservePay_eq_optimalIcc ha hab hgc hgpos hg1 hreg hcut⟩

/-! ### The carrier optimum on `[a, b]` -/

/-- Let the independent buyers share a density `g` on `[a, b]`, with `0 ≤ a < b`, continuous and
positive everywhere on that closed interval and of mass one. Suppose the virtual value is
nondecreasing on `[a, b]`. Then the virtual-score auction’s expected revenue is the greatest
element of
`optimalSupportRevenueSet`: an admissible mechanism realizes it, and it bounds revenue on any
full-measure carriers. The carriers need not contain their support endpoints. -/
theorem isGreatest_optimalSupportRevenueSet_Icc (ha : 0 ≤ a) (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hgpos : ∀ t ∈ Icc a b, 0 < g t)
    (hg1 : ∫ t in a..b, g t = 1) (hreg : MonotoneOn (virtualValue g a b hg1) (Icc a b)) :
    IsGreatest (optimalSupportRevenueSet (iidLawIcc n g a b))
      (∫ t, ∑ i, optimalPayIcc (fun _ : Fin n => g) (fun _ => a) (fun _ => b) (fun _ => hg1) t i
        ∂Measure.pi (iidLawIcc n g a b)) :=
  ⟨optimalIcc_mem_optimalSupportRevenueSet ha hab hgc hgpos hg1 hreg, by
    rintro R ⟨S, p, x, hadm, rfl⟩
    exact integral_sum_pay_le_optimalIcc_of_supportAdmissible ha hab hgc hgpos hg1 hreg hadm⟩

/-- Let the independent buyers share a density `g` on `[a, b]`, with `0 ≤ a < b`, continuous and
positive everywhere on that closed interval and of mass one. Suppose the virtual value is
nondecreasing on `[a, b]`. The carrier optimum on these marginals equals the integral of the
virtual-score
auction's signed total payment under the product law. The equality is obtained from an attained
greatest element, not from assigning a finite value to an unbounded real supremum. -/
theorem optimalSupportRevenue_iidLawIcc_eq (ha : 0 ≤ a) (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hgpos : ∀ t ∈ Icc a b, 0 < g t)
    (hg1 : ∫ t in a..b, g t = 1) (hreg : MonotoneOn (virtualValue g a b hg1) (Icc a b)) :
    optimalSupportRevenue (iidLawIcc n g a b) =
      ∫ t, ∑ i, optimalPayIcc (fun _ : Fin n => g) (fun _ => a) (fun _ => b) (fun _ => hg1) t i
        ∂Measure.pi (iidLawIcc n g a b) :=
  (isGreatest_optimalSupportRevenueSet_Icc ha hab hgc hgpos hg1 hreg).csSup_eq

/-- Let the independent buyers share a density `g` on `[a, b]`, with `0 ≤ a < b`, continuous and
positive everywhere on that closed interval and of mass one. Suppose the virtual value is
nondecreasing on `[a, b]`. For at least one buyer, the anonymous-reserve benchmark equals
`ENNReal.ofReal` of
the optimum over support-admissible mechanisms. The equality uses the density tie comparison;
it does not extend that comparison to laws with atoms. -/
theorem anonymousReserveBenchmark_eq_ofReal_optimalSupportRevenue_Icc [Nonempty (Fin n)]
    (ha : 0 ≤ a) (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hgpos : ∀ t ∈ Icc a b, 0 < g t) (hg1 : ∫ t in a..b, g t = 1)
    (hreg : MonotoneOn (virtualValue g a b hg1) (Icc a b)) :
    anonymousReserveBenchmark (iidLawIcc n g a b) =
      ENNReal.ofReal (optimalSupportRevenue (iidLawIcc n g a b)) := by
  rw [optimalSupportRevenue_iidLawIcc_eq ha hab hgc hgpos hg1 hreg,
    anonymousReserveBenchmark_eq_ofReal_optimalIcc ha hab hgc hgpos hg1 hreg]

/-- For at least one independent buyer with common continuous positive density `g` of mass
one on `[a, b]`, if `0 < a < b` then the anonymous-reserve benchmark is positive. Posting the
lower endpoint always sells and earns at least `a`; with several buyers it can earn more. This
positivity result does not require monotonicity of virtual values. -/
theorem anonymousReserveBenchmark_pos_Icc [Nonempty (Fin n)] (ha : 0 < a) (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hgpos : ∀ t ∈ Icc a b, 0 < g t)
    (hg1 : ∫ t in a..b, g t = 1) :
    0 < anonymousReserveBenchmark (iidLawIcc n g a b) := by
  have := isProbabilityMeasure_iidLawIcc (n := n) hab hgc hgpos hg1
  have h0 : ∀ i, iidLawIcc n g a b i (Iio a) = 0 := fun i => by
    unfold iidLawIcc valueLaw
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply measurableSet_Iio]
    refine measure_mono_null (fun x hx => ?_) measure_empty
    exact absurd hx.2.1 (not_le.2 hx.1)
  have hrev : ENNReal.ofReal a ≤ anonymousReserveRevenue (iidLawIcc n g a b) a := by
    rw [anonymousReserveRevenue_eq _ ha.le, ofReal_mul_pi_le_highestBid _ ha.le]
    have hprod : ∏ i, (iidLawIcc n g a b i (Iio a)).toReal = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary (Fin n))) (by rw [h0]; rfl)
    rw [hprod, sub_zero, mul_one]
    exact le_self_add
  exact (ENNReal.ofReal_pos.2 ha).trans_le
    (hrev.trans (anonymousReserveRevenue_le_benchmark _ ha.le))

/-- For at least one independent buyer with common density `g` on `[a, b]`, assume
`0 < a < b`, `g` continuous and positive on the closed interval, mass one there, and a
nondecreasing virtual value. The reserve benchmark has a positive real value and the ratio of
the carrier optimum to that value equals one. -/
theorem optimalSupportRevenue_div_ar_Icc [Nonempty (Fin n)] (ha : 0 < a) (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hgpos : ∀ t ∈ Icc a b, 0 < g t)
    (hg1 : ∫ t in a..b, g t = 1) (hreg : MonotoneOn (virtualValue g a b hg1) (Icc a b)) :
    0 < (anonymousReserveBenchmark (iidLawIcc n g a b)).toReal ∧
      optimalSupportRevenue (iidLawIcc n g a b) /
        (anonymousReserveBenchmark (iidLawIcc n g a b)).toReal = 1 := by
  have hpos := anonymousReserveBenchmark_pos_Icc (n := n) ha hab hgc hgpos hg1
  have hB := anonymousReserveBenchmark_eq_ofReal_optimalSupportRevenue_Icc (n := n) ha.le hab
    hgc hgpos hg1 hreg
  have hO : 0 < optimalSupportRevenue (iidLawIcc n g a b) := by
    rw [hB] at hpos; exact ENNReal.ofReal_pos.1 hpos
  rw [hB, ENNReal.toReal_ofReal hO.le]
  exact ⟨hO, div_self hO.ne'⟩

/-- **Optimal-to-reserve ratio on a compact nonnegative interval.** Take `n ≥ 1` independent
buyers with the same continuous, everywhere positive density `g` of mass one on `[a, b]`, where
`0 ≤ a < b`. If their virtual value is nondecreasing, the real anonymous-reserve benchmark is
positive and `optimalSupportRevenue / AR.toReal = 1`. This includes `a = 0`; no positive lower
endpoint, atomless virtual-value law, or uniqueness of the cutoff is assumed.

Source: Myerson, *Optimal Auction Design*, Mathematics of Operations Research 6(1), 1981,
§§4–5, for the underlying revenue identity and allocation rule. The positive-denominator ratio
for the library's carrier and inclusive-reserve benchmarks combines the two endpoint cases. -/
theorem optimalSupportRevenue_div_ar_Icc_of_nonneg [Nonempty (Fin n)] (ha : 0 ≤ a) (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hgpos : ∀ t ∈ Icc a b, 0 < g t)
    (hg1 : ∫ t in a..b, g t = 1) (hreg : MonotoneOn (virtualValue g a b hg1) (Icc a b)) :
    0 < (anonymousReserveBenchmark (iidLawIcc n g a b)).toReal ∧
      optimalSupportRevenue (iidLawIcc n g a b) /
        (anonymousReserveBenchmark (iidLawIcc n g a b)).toReal = 1 := by
  rcases eq_or_lt_of_le ha with hzero | hpos
  · subst a
    rw [iidLawIcc_zero]
    refine ⟨?_, iid_regular_density_optimalSupportRevenue_div_ar_eq_one hab hgc hgpos hg1 hreg⟩
    have hp := iidOptimalRevenue_pos (n := n) hab hgc hgpos hg1 hreg
    rwa [anonymousReserveBenchmark_eq_ofReal_iidOptimal hab hgc hgpos hg1 hreg,
      ENNReal.toReal_ofReal hp.le]
  · exact optimalSupportRevenue_div_ar_Icc hpos hab hgc hgpos hg1 hreg

end MathlibExt.GameTheory.MechanismDesign.TriangularFrontier
