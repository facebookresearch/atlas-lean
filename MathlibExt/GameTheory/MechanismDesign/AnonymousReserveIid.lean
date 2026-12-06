/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveRevenue
public import Mathlib.MeasureTheory.Measure.Stieltjes

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.LeftRightLim

@[expose] public section

/-! # Sharpness of `π²/6` for anonymous reserve versus anonymous pricing: i.i.d. bidders

Jin, Lu, Tang and Xiao, Example 2: `N + 1` i.i.d. bidders with CDF
`F(x) = (1 - 1/x)^(1/(N+1))` for `x > 1` and `F(x) = 0` for `x ≤ 1`. Every price above `1`
earns exactly `1`, so the anonymous pricing benchmark is `1`
(`anonymousPricingBenchmark_witness`), while the reserve `1` earns
`1 + ∫₁^∞ P(secondHighestBid > t) dt`, which tends to `1 + ∫₁^∞ (1 - Ψ₂) = π²/6` by Fatou's
lemma; the reverse inequality is `anonymousReserveBenchmark_le`
(`tendsto_anonymousReserveBenchmark_witness`).

* `sSup_generalRatios`: over nonempty finite markets of independent nonnegative values with
  `0 < AP < ∞`, the supremum of `AR/AP` is `π²/6`;
* `sSup_iidRatios`: the same over nonempty finite markets of i.i.d. nonnegative values with
  `0 < AP < ∞`.

This family approaches the supremum; attainment by a finite market is not claimed. The witness
laws are not assumed regular, so sharpness for regular laws is not claimed either. Reference:
Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
*SIAM Journal on Computing*, doi:10.1137/19M126178X; §4.2 of the author version
arXiv:1804.00480v2 (2020).
-/

open MeasureTheory Finset Real Filter Topology
open scoped ENNReal NNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- The witness CDF `x ↦ (1 - 1/max x 1)^(1/(N+1))`. -/
noncomputable def witnessCDFFun (N : ℕ) (x : ℝ) : ℝ :=
  (1 - (max x 1)⁻¹) ^ (((N + 1 : ℕ) : ℝ)⁻¹)

lemma max_one_pos (x : ℝ) : 0 < max x 1 := lt_of_lt_of_le one_pos (le_max_right x 1)

lemma witness_base_nonneg (x : ℝ) : 0 ≤ 1 - (max x 1)⁻¹ :=
  sub_nonneg.2 (inv_le_one_of_one_le₀ (le_max_right x 1))

lemma witness_exp_pos (N : ℕ) : 0 < (((N + 1 : ℕ) : ℝ)⁻¹) := by positivity

lemma continuous_witnessCDFFun (N : ℕ) : Continuous (witnessCDFFun N) :=
  (continuous_const.sub ((continuous_id.max continuous_const).inv₀ fun x =>
    (max_one_pos x).ne')).rpow_const fun _ => Or.inr (witness_exp_pos N).le

lemma monotone_witnessCDFFun (N : ℕ) : Monotone (witnessCDFFun N) := fun x _ hxy =>
  Real.rpow_le_rpow (witness_base_nonneg x)
    (sub_le_sub_left (inv_anti₀ (max_one_pos x) (max_le_max hxy le_rfl)) 1)
    (witness_exp_pos N).le

lemma witnessCDFFun_of_le_one (N : ℕ) {x : ℝ} (hx : x ≤ 1) : witnessCDFFun N x = 0 := by
  rw [witnessCDFFun, max_eq_right hx, inv_one, sub_self,
    Real.zero_rpow (witness_exp_pos N).ne']

lemma witnessCDFFun_pow (N : ℕ) {x : ℝ} (hx : 1 < x) :
    witnessCDFFun N x ^ (N + 1) = 1 - x⁻¹ := by
  rw [witnessCDFFun, max_eq_left hx.le]
  exact Real.rpow_inv_natCast_pow (witness_base_nonneg x |>.trans_eq (by rw [max_eq_left hx.le]))
    (Nat.succ_ne_zero N)

lemma witnessCDFFun_pos (N : ℕ) {x : ℝ} (hx : 1 < x) : 0 < witnessCDFFun N x := by
  rw [witnessCDFFun, max_eq_left hx.le]
  exact Real.rpow_pos_of_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hx)) _

/-- The witness CDF as a Stieltjes function. -/
noncomputable def witnessCDF (N : ℕ) : StieltjesFunction ℝ where
  toFun := witnessCDFFun N
  mono' := monotone_witnessCDFFun N
  right_continuous' _ := (continuous_witnessCDFFun N).continuousAt.continuousWithinAt

lemma witnessCDF_tendsto_atBot (N : ℕ) :
    Tendsto (witnessCDF N) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_le_atBot (1 : ℝ)] with x hx
    exact (witnessCDFFun_of_le_one N hx).symm)

lemma witnessCDF_tendsto_atTop (N : ℕ) :
    Tendsto (witnessCDF N) atTop (𝓝 1) := by
  change Tendsto (witnessCDFFun N) atTop (𝓝 1)
  have h : Tendsto (fun x : ℝ => (max x 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun x => le_max_left x 1) tendsto_id)
  have h2 := (h.const_sub (1 : ℝ)).rpow_const (p := ((N + 1 : ℕ) : ℝ)⁻¹) (Or.inl (by norm_num))
  rw [sub_zero, Real.one_rpow] at h2
  exact h2

/-- The witness value law: `N + 1` copies make Example 2 of Jin–Lu–Tang–Xiao. -/
noncomputable def witnessLaw (N : ℕ) : Measure ℝ := (witnessCDF N).measure

instance (N : ℕ) : IsProbabilityMeasure (witnessLaw N) :=
  (witnessCDF N).isProbabilityMeasure (witnessCDF_tendsto_atBot N) (witnessCDF_tendsto_atTop N)

/-- Example 2: `N + 1` i.i.d. bidders with law `witnessLaw N`. -/
noncomputable def witness (N : ℕ) : Fin (N + 1) → Measure ℝ := fun _ => witnessLaw N

instance (N : ℕ) (i : Fin (N + 1)) : IsProbabilityMeasure (witness N i) := by
  unfold witness; infer_instance

lemma witnessCDFFun_nonneg (N : ℕ) (x : ℝ) : 0 ≤ witnessCDFFun N x :=
  Real.rpow_nonneg (witness_base_nonneg x) _

lemma tendsto_inv_succ : Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine h.congr fun N => ?_
  push_cast; rw [one_div]

lemma witnessLaw_Iic (N : ℕ) (x : ℝ) :
    witnessLaw N (Set.Iic x) = ENNReal.ofReal (witnessCDFFun N x) := by
  rw [witnessLaw, (witnessCDF N).measure_Iic (witnessCDF_tendsto_atBot N), sub_zero]
  rfl

lemma witnessLaw_Iio (N : ℕ) (x : ℝ) :
    witnessLaw N (Set.Iio x) = ENNReal.ofReal (witnessCDFFun N x) := by
  rw [witnessLaw, (witnessCDF N).measure_Iio (witnessCDF_tendsto_atBot N), sub_zero]
  congr 1
  exact leftLim_eq_of_tendsto
    (((continuous_witnessCDFFun N).tendsto x).mono_left nhdsWithin_le_nhds)

lemma witnessLaw_Iio_zero (N : ℕ) : witnessLaw N (Set.Iio 0) = 0 := by
  rw [witnessLaw_Iio, witnessCDFFun_of_le_one N zero_le_one, ENNReal.ofReal_zero]

lemma prod_witness_Iio (N : ℕ) (x : ℝ) :
    ∏ i, witness N i (Set.Iio x) = ENNReal.ofReal (witnessCDFFun N x ^ (N + 1)) := by
  simp only [witness, witnessLaw_Iio, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (witnessCDFFun_nonneg N x) _).symm

lemma ofReal_integral_witness_of_one_lt (N : ℕ) {x : ℝ} (hx : 1 < x) :
    ENNReal.ofReal (∫ v, anonymousReceipt x v ∂Measure.pi (witness N)) = 1 := by
  rw [ofReal_integral_anonymousReceipt _ (zero_lt_one.trans hx).le,
    pi_le_highestBid _ (zero_lt_one.trans hx), prod_witness_Iio,
    witnessCDFFun_pow N hx, ENNReal.ofReal_sub _ (inv_nonneg.2 (zero_lt_one.trans hx).le),
    ENNReal.ofReal_one, ENNReal.sub_sub_cancel ENNReal.one_ne_top
      (ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hx.le)),
    ← ENNReal.ofReal_mul (zero_lt_one.trans hx).le, mul_inv_cancel₀ (zero_lt_one.trans hx).ne',
    ENNReal.ofReal_one]

lemma ofReal_integral_witness_le (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (∫ v, anonymousReceipt x v ∂Measure.pi (witness N)) ≤ 1 := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [ofReal_integral_anonymousReceipt _ hx]
    exact (mul_le_of_le_one_right' prob_le_one).trans (ENNReal.ofReal_le_one.2 hx1)
  · exact (ofReal_integral_witness_of_one_lt N hx1).le

/-- The witness has anonymous pricing benchmark exactly `1`: every price above `1` earns `1`. -/
theorem anonymousPricingBenchmark_witness (N : ℕ) : anonymousPricingBenchmark (witness N) = 1 :=
  le_antisymm (iSup₂_le fun _ hp => ofReal_integral_witness_le N hp)
    (le_iSup₂_of_le (2 : ℝ) (by norm_num : (0 : ℝ) ≤ 2)
      (ofReal_integral_witness_of_one_lt N (by norm_num)).ge)

/-- The real formula `1 - (F t ^ (N + 1) + (N + 1) (1 - F t) F t ^ N)` with
`F = witnessCDFFun N`. At nonnegative thresholds `t` it is the probability that the second-highest
bid of `witness N` exceeds `t` (`pi_witness_lt_secondHighestBid`). At a negative threshold with
one bidder (`N = 0`) it is `0`, while the second-highest bid, which is then `0`, exceeds `t` with
probability `1`. -/
noncomputable def witnessTail (N : ℕ) (t : ℝ) : ℝ :=
  1 - (witnessCDFFun N t ^ (N + 1) +
    ((N : ℝ) + 1) * ((1 - witnessCDFFun N t) * witnessCDFFun N t ^ N))

/-- For a threshold `t ≥ 0`, the second-highest bid of `witness N` exceeds `t` with probability
`witnessTail N t`. -/
lemma pi_witness_lt_secondHighestBid (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi (witness N) {b | t < secondHighestBid b} = ENNReal.ofReal (witnessTail N t) := by
  classical
  rw [pi_lt_secondHighestBid_eq _ ht, witnessTail]
  simp only [witness, witnessLaw_Iic,
    ENNReal.toReal_ofReal (witnessCDFFun_nonneg N t), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  push_cast
  ring_nf

/-- `(N+1)(1 - c^(1/(N+1))) → -log c` for `0 < c < 1`. -/
lemma tendsto_mul_one_sub_rpow {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) * (1 - c ^ (((N + 1 : ℕ) : ℝ)⁻¹))) atTop
      (𝓝 (-Real.log c)) := by
  set L := Real.log c
  have hL : L < 0 := Real.log_neg hc0 hc1
  set y : ℕ → ℝ := fun N => (((N + 1 : ℕ) : ℝ)⁻¹)
  have hy : Tendsto y atTop (𝓝 0) := tendsto_inv_succ
  have hs : Tendsto (fun N => L * y N) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hy.const_mul L, Eventually.of_forall
      fun N => ?_⟩
    exact mul_ne_zero hL.ne (witness_exp_pos N).ne'
  have hslope := ((Real.hasDerivAt_exp 0).tendsto_slope_zero).comp hs
  have hlim := hslope.const_mul (-L)
  simp only [Real.exp_zero, mul_one, zero_add] at hlim
  refine hlim.congr fun N => ?_
  simp only [Function.comp, smul_eq_mul]
  have hyN : y N ≠ 0 := (witness_exp_pos N).ne'
  have hcy : c ^ y N = Real.exp (L * y N) := by rw [Real.rpow_def_of_pos hc0]
  have hN : ((N : ℝ) + 1) = (y N)⁻¹ := by simp [y]
  change -L * ((L * y N)⁻¹ * (Real.exp (L * y N) - 1)) = ((N : ℝ) + 1) * (1 - c ^ y N)
  rw [hcy, hN]
  have hL0 : L ≠ 0 := hL.ne
  field_simp
  ring

/-- Pointwise limit of the witness tail: `P(second > t) → 1 - Ψ₂(t)` for `t > 1`. -/
lemma tendsto_witnessTail {t : ℝ} (ht : 1 < t) :
    Tendsto (fun N => witnessTail N t) atTop (𝓝 (tailBound (1 / t))) := by
  set c := 1 - t⁻¹ with hcdef
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hc0 : 0 < c := sub_pos.2 (inv_lt_one_of_one_lt₀ ht)
  have hc1 : c < 1 := by rw [hcdef]; linarith [inv_pos.2 ht0]
  have hF : ∀ N, witnessCDFFun N t = c ^ (((N + 1 : ℕ) : ℝ)⁻¹) := fun N => by
    rw [witnessCDFFun, max_eq_left ht.le]
  have hFlim : Tendsto (fun N : ℕ => c ^ (((N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 1) := by
    have := (Real.continuousAt_const_rpow hc0.ne').tendsto.comp tendsto_inv_succ
    rw [Real.rpow_zero] at this
    exact this
  have heq : ∀ N, witnessTail N t =
      1 - c - c * ((((N : ℝ) + 1) * (1 - c ^ (((N + 1 : ℕ) : ℝ)⁻¹))) /
        c ^ (((N + 1 : ℕ) : ℝ)⁻¹)) := by
    intro N
    have hpos := witnessCDFFun_pos N ht
    have hpow := witnessCDFFun_pow N ht
    rw [witnessTail, ← hF N, hpow, ← hcdef]
    have hFN : witnessCDFFun N t ^ N = c / witnessCDFFun N t := by
      rw [eq_div_iff hpos.ne', ← pow_succ, hpow]
    rw [hFN]
    field_simp
    ring
  have hlim := ((tendsto_const_nhds (x := 1 - c)).sub
    (((tendsto_mul_one_sub_rpow hc0 hc1).div hFlim one_ne_zero).const_mul c))
  have hval : 1 - c - c * (-Real.log c / 1) = tailBound (1 / t) := by
    rw [tailBound, hcdef, one_div]; ring
  rw [hval] at hlim
  exact hlim.congr fun N => (heq N).symm

lemma antitone_pi_lt_secondHighestBid {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) :
    Antitone fun t : ℝ => Measure.pi μ {b | t < secondHighestBid b} := fun _ _ h =>
  measure_mono fun _ hb => lt_of_le_of_lt h hb

/-- `∫_{t > 1} P(second > t) dt` for the witness. -/
noncomputable def witnessTailIntegral (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi 1, Measure.pi (witness N) {b | t < secondHighestBid b}

/-- Fatou's lemma for the witness: `liminf ∫_{t>1} P(second > t) ≥ π²/6 - 1`. -/
lemma le_liminf_witness_integral :
    ENNReal.ofReal (π ^ 2 / 6 - 1) ≤ liminf witnessTailIntegral atTop := by
  unfold witnessTailIntegral
  have hcongr : ∀ t ∈ Set.Ioi (1 : ℝ),
      liminf (fun N => Measure.pi (witness N) {b | t < secondHighestBid b}) atTop =
        ENNReal.ofReal (tailBound (1 / t)) := by
    intro t ht
    have ht' : (1 : ℝ) < t := ht
    refine Tendsto.liminf_eq ?_
    have := (ENNReal.tendsto_ofReal (tendsto_witnessTail ht'))
    refine this.congr fun N => ?_
    rw [pi_witness_lt_secondHighestBid N (zero_le_one.trans ht'.le)]
  calc ENNReal.ofReal (π ^ 2 / 6 - 1)
      = ∫⁻ t in Set.Ioi 1, ENNReal.ofReal (tailBound (1 / t)) := by
        rw [lintegral_tailBound one_pos, one_mul]
    _ = ∫⁻ t in Set.Ioi 1,
          liminf (fun N => Measure.pi (witness N) {b | t < secondHighestBid b}) atTop :=
        (setLIntegral_congr_fun measurableSet_Ioi hcongr).symm
    _ ≤ _ := lintegral_liminf_le fun N => (antitone_pi_lt_secondHighestBid (witness N)).measurable

lemma anonymousReserveRevenue_witness_one (N : ℕ) :
    anonymousReserveRevenue (witness N) 1 = 1 + witnessTailIntegral N := by
  rw [witnessTailIntegral, anonymousReserveRevenue_eq _ zero_le_one, pi_le_highestBid _ one_pos,
    prod_witness_Iio,
    witnessCDFFun_of_le_one N le_rfl, zero_pow (Nat.succ_ne_zero N), ENNReal.ofReal_zero,
    tsub_zero, ENNReal.ofReal_one, one_mul]

/-- **Theorem 2 of Jin–Lu–Tang–Xiao, lower bound (i.i.d. general setting).** The witness family
has anonymous pricing benchmark `1` and anonymous reserve benchmark tending to `π²/6`. -/
theorem tendsto_anonymousReserveBenchmark_witness :
    Tendsto (fun N => anonymousReserveBenchmark (witness N)) atTop
      (𝓝 (ENNReal.ofReal (π ^ 2 / 6))) := by
  have hupper : ∀ N, anonymousReserveBenchmark (witness N) ≤ ENNReal.ofReal (π ^ 2 / 6) :=
    fun N => by
      have := anonymousReserveBenchmark_le (witness N)
      rwa [anonymousPricingBenchmark_witness, mul_one] at this
  have hlow : ∀ N, 1 + witnessTailIntegral N ≤ anonymousReserveBenchmark (witness N) :=
    fun N => by
      rw [← anonymousReserveRevenue_witness_one]
      exact anonymousReserveRevenue_le_benchmark _ zero_le_one
  refine tendsto_of_le_liminf_of_limsup_le ?_ (limsup_le_of_le (by isBoundedDefault)
    (Eventually.of_forall hupper)) (by isBoundedDefault) (by isBoundedDefault)
  have hmap : liminf (fun N => 1 + witnessTailIntegral N) atTop =
      1 + liminf witnessTailIntegral atTop :=
    liminf_const_add atTop witnessTailIntegral 1 (by isBoundedDefault) (by isBoundedDefault)
  have s1 : ENNReal.ofReal (π ^ 2 / 6) = 1 + ENNReal.ofReal (π ^ 2 / 6 - 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one basel_sub_one_nonneg]
    congr 1; ring
  have s2 : 1 + ENNReal.ofReal (π ^ 2 / 6 - 1) ≤ 1 + liminf witnessTailIntegral atTop :=
    add_le_add le_rfl le_liminf_witness_integral
  have s3 : liminf (fun N => 1 + witnessTailIntegral N) atTop ≤
      liminf (fun N => anonymousReserveBenchmark (witness N)) atTop :=
    liminf_le_liminf (Eventually.of_forall hlow) (by isBoundedDefault) (by isBoundedDefault)
  rw [s1]
  exact s2.trans (hmap.symm.trans_le s3)

/-- Admissible environments: probability laws `μ i` of independent values with `μ i (Iio 0) = 0`
(nonnegative values) whose anonymous pricing benchmark satisfies `0 < AP < ∞`. -/
def IsAdmissible {n : ℕ} (μ : Fin n → Measure ℝ) : Prop :=
  (∀ i, IsProbabilityMeasure (μ i)) ∧ (∀ i, μ i (Set.Iio 0) = 0) ∧
    anonymousPricingBenchmark μ ≠ 0 ∧ anonymousPricingBenchmark μ ≠ ⊤

/-- All ratios `AR/AP` over admissible environments with finitely many (at least one) bidders,
that is nonempty finite markets of independent nonnegative values with `0 < AP < ∞`
(asymmetric general setting). -/
def generalRatios : Set ℝ≥0∞ :=
  {r | ∃ (n : ℕ) (μ : Fin (n + 1) → Measure ℝ), IsAdmissible μ ∧
    r = anonymousReserveBenchmark μ / anonymousPricingBenchmark μ}

/-- All ratios `AR/AP` over admissible i.i.d. environments with finitely many (at least one)
bidders, that is nonempty finite markets of i.i.d. nonnegative values with `0 < AP < ∞` (i.i.d.
general setting). -/
def iidRatios : Set ℝ≥0∞ :=
  {r | ∃ (n : ℕ) (ν : Measure ℝ), IsAdmissible (fun _ : Fin (n + 1) => ν) ∧
    r = anonymousReserveBenchmark (fun _ : Fin (n + 1) => ν) /
      anonymousPricingBenchmark (fun _ : Fin (n + 1) => ν)}

lemma witness_isAdmissible (N : ℕ) : IsAdmissible (witness N) :=
  ⟨fun _ => inferInstance, fun _ => witnessLaw_Iio_zero N,
    by simp [anonymousPricingBenchmark_witness], by simp [anonymousPricingBenchmark_witness]⟩

lemma iidRatios_subset : iidRatios ⊆ generalRatios := by
  rintro r ⟨n, ν, h, rfl⟩
  exact ⟨n, _, h, rfl⟩

lemma le_basel_of_mem_generalRatios {r : ℝ≥0∞} (hr : r ∈ generalRatios) :
    r ≤ ENNReal.ofReal (π ^ 2 / 6) := by
  obtain ⟨n, μ, ⟨hprob, -, -, -⟩, rfl⟩ := hr
  exact ENNReal.div_le_of_le_mul (anonymousReserveBenchmark_le μ)

lemma witness_mem_iidRatios (N : ℕ) : anonymousReserveBenchmark (witness N) ∈ iidRatios :=
  ⟨N, witnessLaw N, witness_isAdmissible N, by
    change anonymousReserveBenchmark (witness N) =
      anonymousReserveBenchmark (witness N) / anonymousPricingBenchmark (witness N)
    rw [anonymousPricingBenchmark_witness, div_one]⟩

/-- **Theorem 2 of Jin–Lu–Tang–Xiao (i.i.d. general setting).** Over nonempty finite markets of
i.i.d. nonnegative values with `0 < AP < ∞`, the supremum of `AR/AP` is `π²/6`. -/
theorem sSup_iidRatios : sSup iidRatios = ENNReal.ofReal (π ^ 2 / 6) :=
  le_antisymm (sSup_le fun _ hr => le_basel_of_mem_generalRatios (iidRatios_subset hr))
    (le_of_tendsto' tendsto_anonymousReserveBenchmark_witness fun N =>
      le_sSup (witness_mem_iidRatios N))

/-- **Theorem 2 of Jin–Lu–Tang–Xiao (asymmetric general setting).** Over nonempty finite markets
of independent nonnegative values with `0 < AP < ∞`, the supremum of `AR/AP` is `π²/6`. -/
theorem sSup_generalRatios : sSup generalRatios = ENNReal.ofReal (π ^ 2 / 6) :=
  le_antisymm (sSup_le fun _ hr => le_basel_of_mem_generalRatios hr)
    (le_of_tendsto' tendsto_anonymousReserveBenchmark_witness fun N =>
      le_sSup (iidRatios_subset (witness_mem_iidRatios N)))

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
