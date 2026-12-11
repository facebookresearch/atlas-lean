/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.ReserveTail
public import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.TriangularInfLaw
public import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-! # A computable certificate for reserve revenue

`reserveRevenue_le_of_grid` bounds the revenue of the second-price auction with anonymous
reserve `r` for every `r` in `[0, K / den]`, from probability bounds at the grid points `m / den`.
When the value laws have rational CDFs at those points, the bounds and the cell inequalities can
be computed exactly in `ℚ`. This file provides that computation and its soundness:

* `secondTail g = 1 - (∏ i, g i + ∑ i, (1 - g i) ∏_{j ≠ i} g j)`, an expression in arbitrary
  rationals `g i`. When the values are independent and `g i = Pr[vᵢ ≤ t]` are the closed marginal
  CDFs at a point `t ≥ 0`, it is the probability that the second-highest value strictly exceeds
  `t` (`pi_lt_secondHighestBid_eq`). Marginal CDFs alone do not determine that probability: two
  bidders with one common fair value in `{0, 2}` have both closed CDFs `1/2` at `1`, so
  `secondTail` gives `1/4`, while both exceed `1` with probability `1/2`;
* `gridD l k = ceilQ (1 - ∏ i, l k i)`. With independent values and the strict marginal CDFs
  `l k i = Pr[vᵢ < k / den]`, `1 - ∏ i, l k i` is the probability that some value reaches
  `k / den`, ties included (`anonymousSaleProbability_eq`). For the equally likely profiles
  `(0, 2)` and `(2, 0)` the strict CDFs at `1` are `1/2`, giving `3/4`, although some value
  reaches `1` surely;
* `gridCheck den K A g l`: a Boolean that rounds every bound up to a multiple of `10⁻⁷`
  (`ceilQ`), accumulates the tail sums from the top of the grid down, and checks every cell
  against `A`: `gridD l 0 ≥ 1` and, for each `k < K`,
  `(k + 1) / den * gridD l k + ∑_{k < m < K} gridC g m / den ≤ A`;
* `reserveRevenue_le_of_gridCheck`: if the check returns `true` (which the kernel can decide
  with `decide +kernel`), the reserve revenue is at most `A` at every reserve `0 ≤ r ≤ K / den`.
  It assumes `den > 0`, `K > 0`, at least one bidder, independent values (the product of
  probability laws `μ i`), the closed CDF values `g m i = Pr[vᵢ ≤ m / den]` and the strict ones
  `l k i = Pr[vᵢ < k / den]` at the grid points below `K`, and an almost-sure bound
  `K / den` on the second-highest value (not on the highest). Reserves above `K / den` are not
  covered: for point masses at `1` and `1/2` the check passes with `A = 1/2` on `[0, 1/2]`, while
  the reserve `1` earns `1`.

Instances only state their CDFs at the grid points as rational functions; no table of
constants is stored. The sale probability is `anonymousSaleProbability_eq` and the tail of the
second-highest value is `pi_lt_secondHighestBid_eq`, both evaluated exactly. Closed forms for
the laws used here, at points `t ≥ 0`, are `triLaw_real_Iic_cast`, `triLaw_real_Iio_cast`
(`triLaw`), `triangularInfLaw_real_Iic_cast`, `triangularInfLaw_real_Iio_cast`, and, at every
point, `dirac_real_Iic_cast` and `dirac_real_Iio_cast`. A `TriParam` has top value `v > 0` and
finite scale `r > 0`, not atom mass. Jin, Lu, Tang and Xiao's triangular law `TRI(v, q)` (top
value `v`, atom of mass `q` at `v`) with `v > 0` and `0 < q < 1` is `triLaw` with scale
`r = v q / (1 - q)`, whose atom has mass `q = r / (v + r)`. For `q = 1` their law is the point
mass at `v`, which no finite positive scale gives; use `Measure.dirac v`. Reference: Y. Jin,
P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", *SIAM Journal on
Computing*, doi:10.1137/19M126178X; §2.1 of the author version, arXiv:1804.00480v2 (2020).
-/

open Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ## Rational certificate data -/

/-- Round up to a multiple of `10⁻⁷`. -/
def ceilQ (x : ℚ) : ℚ := ((⌈x * 10000000⌉ : ℤ) : ℚ) / 10000000

theorem le_ceilQ (x : ℚ) : x ≤ ceilQ x := by
  unfold ceilQ
  rw [le_div_iff₀ (by norm_num)]
  exact Int.le_ceil _

/-- The rational expression `1 - (∏ i, g i + ∑ i, (1 - g i) ∏_{j ≠ i} g j)` in arbitrary
rationals `g i`. For independent values and the closed marginal CDFs `g i = Pr[vᵢ ≤ t]` at a
point `t ≥ 0` it is the probability that the second-highest value strictly exceeds `t`
(`pi_lt_secondHighestBid_eq`); for correlated values with the same marginals it need not be. -/
def secondTail {n : ℕ} (g : Fin n → ℚ) : ℚ :=
  1 - ((∏ i, g i) + ∑ i, (1 - g i) * ∏ j ∈ Finset.univ.erase i, g j)

/-- `max 0 (ceilQ (secondTail (g m)))`: `secondTail (g m)` rounded up to a multiple of `10⁻⁷`,
and at least `0`. With independent values and closed marginal CDFs at a grid point `m / den ≥ 0`
it bounds the probability that the second-highest value strictly exceeds `m / den`. -/
def gridC {n : ℕ} (g : ℕ → Fin n → ℚ) (m : ℕ) : ℚ := max 0 (ceilQ (secondTail (g m)))

/-- `ceilQ (1 - ∏ i, l k i)`, from arbitrary rationals `l k i`. With independent values and the
strict marginal CDFs `l k i = Pr[vᵢ < k / den]` at a grid point `k / den > 0`, it bounds the
probability that some value reaches `k / den`, ties included (`anonymousSaleProbability_eq`). -/
def gridD {n : ℕ} (l : ℕ → Fin n → ℚ) (k : ℕ) : ℚ := ceilQ (1 - ∏ i, l k i)

/-- For zero cells the result is `true`. With `k + 1` cells and accumulator `acc`, first check
`(k + 1) / den * D k + acc ≤ A`, then check the remaining `k` cells with accumulator
`C k / den + acc`. Thus each cell uses the rounded tail bounds above it.
The implication from a passing loop to all its cell inequalities is `gridLoop_spec`. -/
def gridLoop (den : ℕ) (A : ℚ) (C D : ℕ → ℚ) : ℕ → ℚ → Bool
  | 0, _ => true
  | k + 1, acc =>
    decide (((k + 1 : ℕ) : ℚ) / den * D k + acc ≤ A) && gridLoop den A C D k (C k / den + acc)

theorem gridLoop_spec {den : ℕ} {A : ℚ} {C D : ℕ → ℚ} :
    ∀ (j : ℕ) (acc : ℚ), gridLoop den A C D j acc = true → ∀ k, k < j →
      ((k + 1 : ℕ) : ℚ) / den * D k + ((∑ m ∈ Finset.Ico (k + 1) j, C m / den) + acc) ≤ A := by
  intro j
  induction j with
  | zero => intro _ _ k hk; omega
  | succ j ih =>
    intro acc h k hk
    simp only [gridLoop, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · have := ih _ h.2 k hk
      rw [Finset.sum_Ico_succ_top (by omega)]
      linarith
    · simpa using h.1

/-- **The rational grid certificate.** The Boolean `gridCheck den K A g l` tests both
`1 ≤ gridD l 0` and `gridLoop den A (gridC g) (gridD l) K 0`. At each cell it compares the
rounded sale bound times the cell's upper endpoint, plus the accumulated rounded tail bounds,
with `A`. The inputs `A`, `g m i`, and `l k i` are rational numbers; the probability and
support assumptions for auction revenue are those of `reserveRevenue_le_of_gridCheck`. -/
def gridCheck {n : ℕ} (den K : ℕ) (A : ℚ) (g l : ℕ → Fin n → ℚ) : Bool :=
  decide (1 ≤ gridD l 0) && gridLoop den A (gridC g) (gridD l) K 0

/-! ## Soundness -/

variable {n : ℕ} [Nonempty (Fin n)]

/-- **Reserve revenue from zero through the last grid point.** Let `den > 0`,
`K > 0`, and let `μ i` be probability laws of `n ≥ 1` independent values. If, at the grid points
below `K`, the closed CDF values are `Pr[vᵢ ≤ m / den] = g m i` and the strict ones are
`Pr[vᵢ < k / den] = l k i`, the second-highest value (not the highest) is almost surely at most
`K / den`, and `gridCheck den K A g l = true`, then every reserve `0 ≤ r ≤ K / den` earns at most
`A`. Nothing is claimed for reserves above `K / den`. -/
theorem reserveRevenue_le_of_gridCheck (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {den K : ℕ} (hden : 0 < den) (hK : 0 < K) {A : ℚ}
    {g l : ℕ → Fin n → ℚ}
    (hg : ∀ m, m < K → ∀ i, (μ i).real (Iic ((m : ℝ) / den)) = g m i)
    (hl : ∀ k, k < K → ∀ i, (μ i).real (Iio ((k : ℝ) / den)) = l k i)
    (htop : ∀ᵐ b ∂Measure.pi μ, secondHighestBid b ≤ (K : ℝ) / den)
    (hcheck : gridCheck den K A g l = true) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (K : ℝ) / den) :
    ∫ b, reserveReceipt r b ∂Measure.pi μ ≤ A := by
  classical
  simp only [gridCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  refine reserveRevenue_le_of_grid μ (fun m : ℕ => (m : ℝ) / den) K hK (by simp)
    (fun m _ => by gcongr; simp) htop (fun k => (gridD l k : ℝ)) (fun m => (gridC g m : ℝ))
    (by exact_mod_cast hcheck.1) ?_ ?_ ?_ hr0 hr
  · intro k hk
    have hD : (((1 - ∏ i, l k i : ℚ)) : ℝ) ≤ (gridD l k : ℝ) := by
      exact_mod_cast le_ceilQ (1 - ∏ i, l k i)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine measureReal_le_one.trans ?_
      exact_mod_cast hcheck.1
    · have hp : (0 : ℝ) < (k : ℝ) / den := by positivity
      have hset : {b : Fin n → ℝ | (k : ℝ) / den ≤ highestBid b} =
          {b | ∃ i, (k : ℝ) / den ≤ b i} := by
        ext b; exact le_highestBid_iff hp
      rw [hset, anonymousSaleProbability_eq]
      simp only [hl k hk]
      refine le_of_eq_of_le ?_ hD
      push_cast; rfl
  · intro m hm
    have ht : (0 : ℝ) ≤ (m : ℝ) / den := by positivity
    rw [measureReal_def, pi_lt_secondHighestBid_eq μ ht]
    simp only [← measureReal_def, hg m hm]
    have hc : ((secondTail (g m) : ℚ) : ℝ) ≤ (gridC g m : ℝ) := by
      exact_mod_cast (le_ceilQ _).trans (le_max_right _ _)
    have hc0 : (0 : ℝ) ≤ (gridC g m : ℝ) := by exact_mod_cast le_max_left _ _
    rw [ENNReal.toReal_ofReal']
    refine max_le (le_of_eq_of_le ?_ hc) hc0
    simp only [secondTail]
    push_cast
    rfl
  · intro k hk
    have h := gridLoop_spec K 0 hcheck.2 k hk
    rw [add_zero] at h
    have hR : (((((k + 1 : ℕ) : ℚ) / den * gridD l k +
        ∑ m ∈ Finset.Ico (k + 1) K, gridC g m / den : ℚ)) : ℝ) ≤ (A : ℝ) := by exact_mod_cast h
    refine le_of_eq_of_le ?_ hR
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    field_simp
    ring

/-! ## Rational CDFs of the laws used by the instances -/

/-- The closed CDF of `triLaw θ` (top value `θ.v`, scale `θ.r`) at a point `x ≥ 0`:
`x / (x + θ.r)` for `x < θ.v` and `1` from `θ.v` on. Below `0` the CDF is `0`, not this
formula. -/
theorem triLaw_real_Iic_eq (θ : TriParam) {x : ℝ} (hx : 0 ≤ x) :
    (triLaw θ).real (Iic x) = if θ.v ≤ x then 1 else x / (x + θ.r) := by
  rw [measureReal_def, triLaw_Iic, triCDFFun]
  split_ifs with h
  · simp
  · rw [ENNReal.toReal_ofReal (triG_nonneg θ.r_pos _), triG, max_eq_left hx]

/-- The strict CDF `Pr[V < x]` of `triLaw θ` at a point `x ≥ 0`: `x / (x + θ.r)` for
`x ≤ θ.v` (the atom at `θ.v` is not yet counted at `x = θ.v`) and `1` above `θ.v`. Below `0` it
is `0`, not this formula. -/
theorem triLaw_real_Iio_eq (θ : TriParam) {x : ℝ} (hx : 0 ≤ x) :
    (triLaw θ).real (Iio x) = if θ.v < x then 1 else x / (x + θ.r) := by
  rw [measureReal_def, triLaw_Iio]
  split_ifs with h
  · simp
  · rw [ENNReal.toReal_ofReal (triG_nonneg θ.r_pos _), triG, max_eq_left hx]

/-- Rational form of `triLaw_real_Iic_eq`: for rational `v = θ.v`, `r = θ.r` and `t ≥ 0`, the
closed CDF at `t` is `t / (t + r)` if `t < v` and `1` otherwise. -/
theorem triLaw_real_Iic_cast (θ : TriParam) {v r t : ℚ} (hv : θ.v = v) (hr : θ.r = r)
    (ht : 0 ≤ t) :
    (triLaw θ).real (Iic (t : ℝ)) = ((if v ≤ t then 1 else t / (t + r) : ℚ) : ℝ) := by
  rw [triLaw_real_Iic_eq θ (by exact_mod_cast ht), hv, hr]
  by_cases h : v ≤ t
  · rw [ite_eq_left (by exact_mod_cast h), ite_eq_left h, Rat.cast_one]
  · rw [ite_eq_right (by exact_mod_cast h), ite_eq_right h]
    push_cast; rfl

/-- Rational form of `triLaw_real_Iio_eq`: for rational `v = θ.v`, `r = θ.r` and `t ≥ 0`, the
strict CDF at `t` is `t / (t + r)` if `t ≤ v` and `1` otherwise. -/
theorem triLaw_real_Iio_cast (θ : TriParam) {v r t : ℚ} (hv : θ.v = v) (hr : θ.r = r)
    (ht : 0 ≤ t) :
    (triLaw θ).real (Iio (t : ℝ)) = ((if v < t then 1 else t / (t + r) : ℚ) : ℝ) := by
  rw [triLaw_real_Iio_eq θ (by exact_mod_cast ht), hv, hr]
  by_cases h : v < t
  · rw [ite_eq_left (by exact_mod_cast h), ite_eq_left h, Rat.cast_one]
  · rw [ite_eq_right (by exact_mod_cast h), ite_eq_right h]
    push_cast; rfl

/-- The closed CDF of `triangularInfLaw` at a rational `t ≥ 0` is `t / (t + 1)`. -/
theorem triangularInfLaw_real_Iic_cast {t : ℚ} (ht : 0 ≤ t) :
    triangularInfLaw.real (Iic (t : ℝ)) = ((t / (t + 1) : ℚ) : ℝ) := by
  rw [triangularInfLaw_real_Iic (by exact_mod_cast ht)]
  push_cast; rfl

/-- The strict CDF of `triangularInfLaw` at a rational `t ≥ 0` is `t / (t + 1)` (no atoms). -/
theorem triangularInfLaw_real_Iio_cast {t : ℚ} (ht : 0 ≤ t) :
    triangularInfLaw.real (Iio (t : ℝ)) = ((t / (t + 1) : ℚ) : ℝ) := by
  rw [triangularInfLaw_real_Iio (by exact_mod_cast ht)]
  push_cast; rfl

/-- The closed CDF of the point mass at a rational `v`, at every rational `t`: `1` if `v ≤ t`,
else `0`. -/
theorem dirac_real_Iic_cast (v t : ℚ) :
    (Measure.dirac (v : ℝ)).real (Iic (t : ℝ)) = ((if v ≤ t then 1 else 0 : ℚ) : ℝ) := by
  by_cases h : v ≤ t
  · have h' : (v : ℝ) ≤ t := by exact_mod_cast h
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, h, h']
  · have h' : ¬ (v : ℝ) ≤ t := by exact_mod_cast h
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, h, h']

/-- The strict CDF of the point mass at a rational `v`, at every rational `t`: `1` if `v < t`,
else `0` (a value equal to `t` is not below it). -/
theorem dirac_real_Iio_cast (v t : ℚ) :
    (Measure.dirac (v : ℝ)).real (Iio (t : ℝ)) = ((if v < t then 1 else 0 : ℚ) : ℝ) := by
  by_cases h : v < t
  · have h' : (v : ℝ) < t := by exact_mod_cast h
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, h, h']
  · have h' : ¬ (v : ℝ) < t := by exact_mod_cast h
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, h, h']

/-- A triangular law is almost surely at most its top value. -/
theorem ae_triLaw_le (θ : TriParam) : ∀ᵐ x ∂triLaw θ, x ∈ Iic θ.v := by
  rw [ae_iff]
  have h : {x | x ∉ Iic θ.v} = (Iic θ.v)ᶜ := by ext; simp
  rw [h, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, triLaw_Iic,
    triCDFFun, ite_eq_left le_rfl, ENNReal.ofReal_one, tsub_self]

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
