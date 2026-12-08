/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.TriangularOptimalAuction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Optimal auctions with an independent shifted equal-revenue buyer and finite triangular buyers

Isolated limiting extension of Lemma 1 of Jin, Lu, Tang and Xiao (*SIAM J. Comput.* 49(5)
(2020), 927–958; arXiv:1804.00480v2, §2.1 (triangular laws and `TRI(∞)`), §2.2 Lemma 1, proved
in Appendix B) to an environment `Fin.cons μ₀ ν` combining one shifted equal-revenue buyer
`IsEqualRevenueLaw μ₀ c` (`c > 0`, matching `TRI(∞)` at `c = 1`) with `n` independent
finite-parameter triangular or point-mass buyers (`IsFiniteTriangularLawWith (ν i) (v i) (q i)`).

## Shifted equal-revenue law and finite versus limiting distinction

`IsEqualRevenueLaw μ₀ c` is the shifted form of the equal-revenue law: its CDF is `p / (p + c)`
and its tail acceptance probability is `c / (p + c)` on `[0, ∞)` (at `c = 1`, Jin et al. §2.1's
`TRI(∞)` with limitation CDF `p / (p + 1)`). Posting any finite price `p ≥ 0` earns
`p * c / (p + c) < c`, which strictly increases to `c` as `p → ∞` without reaching `c`
(`IsEqualRevenueLaw.postedRevenue_lt`, `IsEqualRevenueLaw.strictMonoOn_postedRevenue`,
`IsEqualRevenueLaw.tendsto_postedRevenue_atTop`). It is not the standard Pareto equal-revenue
law with tail `c / p` on `[c, ∞)`, whose posted-price revenue is constantly `c`.

Its raw revenue curve is `c * (1 - u)`, with nonzero endpoint mass `limitAtZero = c > 0` at
infinity and strictly negative right slope `-c` on `(0, 1)`. It is strictly disjoint from
finite-parameter triangular laws (`IsEqualRevenueLaw.not_isFiniteTriangularLaw`).

## One buyer alone

For a single buyer with this law, every truthful, individually rational single-agent mechanism with
allocation in `[0, 1]` and integrable payment earns strictly less than `c`
(`IsEqualRevenueLaw.integral_payment_lt_support`, `IsEqualRevenueLaw.integral_payment_lt_ae`), while
posted prices earn `p * c / (p + c)`, which is arbitrarily close to `c`. So `c` is the least upper
bound of single-buyer revenue (`IsEqualRevenueLaw.isLUB_integral_payment_support`,
`IsEqualRevenueLaw.isLUB_integral_payment_ae`) and no mechanism in either class attains it. This
strict single-buyer statement is not a statement of Jin et al., whose comparison concerns finite-top
laws, and its proof here is not taken from their paper. Nothing here concludes nonattainment for
markets with further buyers.

Accordingly, for `Fin.cons μ₀ ν`:
* Every support-admissible (and hence every Bayesian-admissible) mechanism earns at most
  `c + S`, where `S = sequentialPostedPriceRevenue ν σ v` is the descending-top sequential
  posted-price revenue of the finite buyers
  (`integral_sum_payment_le_equalRevenue_add_descendingSPM_support`,
  `ofReal_integral_sum_payment_le_equalRevenue_add_sum_one`).
* Offering buyer `0` a finite price `H ≥ 0` first (`consOrder σ`) and then offering `ν` their
  top values in descending order earns `(H / (H + c)) * (c + S)`
  (`sequentialPostedPriceRevenue_equalRevenue_cons`), approaching `c + S` within any `ε > 0`
  as `H → ∞` (`exists_finitePrice_spm_ge_equalRevenue_add_descendingSPM`).
* Therefore `c + S` is the exact `IsLUB` over admissible mechanisms and equals
  `sequentialPostedPriceBenchmark (Fin.cons μ₀ ν)`
  (`isLUB_equalRevenue_cons_supportOptimalRevenue`, `isLUB_equalRevenue_cons_optimalRevenue`,
  `sequentialPostedPriceBenchmark_equalRevenue_cons`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ### Equal-revenue law `TRI(∞)` of scale `c > 0` -/

/-- **Shifted equal-revenue law of scale `c`** (Jin et al. §2.1's `TRI(∞)` at `c = 1`): a
probability measure `μ` on `ℝ` with `c > 0`, `μ (Iio 0) = 0` and tail acceptance
`acceptProb μ p = c / (p + c)` for every `p ≥ 0`. -/
structure IsEqualRevenueLaw (μ : Measure ℝ) (c : ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  c_pos : 0 < c
  measure_Iio_zero : μ (Iio 0) = 0
  acceptProb_eq : ∀ p, 0 ≤ p → acceptProb μ p = c / (p + c)

/-- The posted price `p` sells exactly at values `t ≥ p` (a tie buys) and charges `p` then; no
value gains by reporting another one. -/
private theorem postedPrice_ic (p s t : ℝ) :
    t * (Ici p).indicator (fun _ => (1 : ℝ)) s - (Ici p).indicator (fun _ => p) s ≤
      truthfulUtility ((Ici p).indicator fun _ => 1) ((Ici p).indicator fun _ => p) t := by
  simp only [truthfulUtility, Set.indicator_apply, Set.mem_Ici]
  split_ifs <;> nlinarith

private theorem postedPrice_ir {p : ℝ} (t : ℝ) :
    0 ≤ truthfulUtility ((Ici p).indicator fun _ => (1 : ℝ)) ((Ici p).indicator fun _ => p) t := by
  simp only [truthfulUtility, Set.indicator_apply, Set.mem_Ici]
  split_ifs <;> nlinarith

private theorem postedPrice_mem (p t : ℝ) :
    (Ici p).indicator (fun _ => (1 : ℝ)) t ∈ Icc (0 : ℝ) 1 := by
  simp only [Set.indicator_apply]
  split_ifs <;> norm_num

namespace IsEqualRevenueLaw

variable {μ : Measure ℝ} {c : ℝ} (h : IsEqualRevenueLaw μ c)
include h

/-- For the shifted equal-revenue law `μ` of scale `c` (`IsEqualRevenueLaw μ c`), every price `p
≤ 0` is accepted with probability `1`. -/
theorem acceptProb_of_nonpos {p : ℝ} (hp : p ≤ 0) : acceptProb μ p = 1 := by
  have := h.isProbabilityMeasure
  exact le_antisymm (acceptProb_le_one p)
    ((acceptProb_zero h.measure_Iio_zero).symm.trans_le (acceptProb_antitone hp))

/-- For the shifted equal-revenue law `μ` of scale `c` (`IsEqualRevenueLaw μ c`), posting a
price `p ≥ 0` earns `p * acceptProb μ p = p * c / (p + c)`. -/
theorem postedRevenue_eq {p : ℝ} (hp : 0 ≤ p) : p * acceptProb μ p = p * c / (p + c) := by
  rw [h.acceptProb_eq p hp, mul_div_assoc]

/-- Every finite price `p ≥ 0` earns strictly less than `c` under the shifted equal-revenue law. -/
theorem postedRevenue_lt {p : ℝ} (hp : 0 ≤ p) : p * acceptProb μ p < c := by
  rw [h.postedRevenue_eq hp, div_lt_iff₀ (by linarith [h.c_pos])]
  nlinarith [h.c_pos]

/-- For the shifted equal-revenue law `μ` of scale `c` (`IsEqualRevenueLaw μ c`), posted-price
revenue `p ↦ p * acceptProb μ p` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_postedRevenue : StrictMonoOn (fun p => p * acceptProb μ p) (Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  dsimp only
  rw [h.postedRevenue_eq hp₁, h.postedRevenue_eq hp₂]
  have h1 : 0 < p₁ + c := by linarith [h.c_pos, mem_Ici.mp hp₁]
  have h2 : 0 < p₂ + c := by linarith [h.c_pos, mem_Ici.mp hp₂]
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [sq_pos_of_pos h.c_pos]

/-- For the shifted equal-revenue law `μ` of scale `c` (`IsEqualRevenueLaw μ c`), posted-price
revenue `p * acceptProb μ p` tends to `c` as `p → ∞`. -/
theorem tendsto_postedRevenue_atTop : Tendsto (fun p => p * acceptProb μ p) atTop (𝓝 c) := by
  have hlim : Tendsto (fun p : ℝ => c * (1 + c / p)⁻¹) atTop (𝓝 c) := by
    have hinv : Tendsto (fun p : ℝ => c / p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hadd : Tendsto (fun p : ℝ => 1 + c / p) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv
    simpa using (hadd.inv₀ one_ne_zero).const_mul c
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  rw [h.postedRevenue_eq hp.le]
  have hden : p + c ≠ 0 := by linarith [h.c_pos]
  have hp0 : p ≠ 0 := hp.ne'
  field_simp

/-- An equal-revenue law is never a finite-parameter triangular or point-mass law, because its
acceptance probability stays strictly positive at every finite price. -/
theorem not_isFiniteTriangularLaw : ¬ IsFiniteTriangularLaw μ := by
  rintro ⟨v, q, hfin⟩
  have h1 : 0 < acceptProb μ (v + 1) := by
    have hv1 : 0 ≤ v + 1 := by linarith [hfin.v_nonneg]
    rw [h.acceptProb_eq (v + 1) hv1]
    have hc := h.c_pos
    positivity
  have h2 : acceptProb μ (v + 1) = 0 := by
    have hsub : Ici (v + 1) ⊆ Ioi v := fun x hx => lt_of_lt_of_le (by linarith) hx
    have hzero : μ (Ici (v + 1)) = 0 := measure_mono_null hsub hfin.measure_Ioi_top
    rw [acceptProb, measureReal_def, hzero, ENNReal.toReal_zero]
  linarith

/-- For the shifted equal-revenue law `μ` of scale `c` (`IsEqualRevenueLaw μ c`) and `0 < u ≤
1`, the quantile price at `u` is `quantilePrice μ u = c * (1 - u) / u`. -/
theorem quantilePrice_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    quantilePrice μ u = c * (1 - u) / u := by
  have := h.isProbabilityMeasure
  have hc := h.c_pos
  have hset : {p | u ≤ acceptProb μ p} = Iic (c * (1 - u) / u) := by
    ext p
    simp only [mem_ofPred_eq, mem_Iic]
    rcases le_or_gt p 0 with hp | hp
    · rw [h.acceptProb_of_nonpos hp]
      have hnn : 0 ≤ c * (1 - u) / u := div_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hu1)) hu0.le
      exact ⟨fun _ => hp.trans hnn, fun _ => hu1⟩
    · rw [h.acceptProb_eq p hp.le, le_div_iff₀ (add_pos hp hc), le_div_iff₀ hu0]
      constructor <;> intro h' <;> nlinarith
  rw [quantilePrice, hset, csSup_Iic]

/-- For the shifted equal-revenue law `μ` of scale `c` (`IsEqualRevenueLaw μ c`) and `0 < u ≤
1`, the raw revenue curve at `u` is `revenueCurve μ u = c * (1 - u)`. -/
theorem revenueCurve_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    revenueCurve μ u = c * (1 - u) := by
  rw [revenueCurve, h.quantilePrice_eq hu0 hu1]
  field_simp

/-- **Shifted equal-revenue laws are regular.** If `μ` is the shifted equal-revenue law of scale `c`
(`IsEqualRevenueLaw μ c`), then `IsRegular μ`. -/
theorem isRegular : IsRegular μ := by
  have := h.isProbabilityMeasure
  have hlin : ConcaveOn ℝ (Ioc (0 : ℝ) 1) fun u : ℝ => c * (1 - u) := by
    have h1 := (concaveOn_const c (convex_Ioc (0 : ℝ) 1)).sub
      ((convexOn_id (convex_Ioc (0 : ℝ) 1)).smul h.c_pos.le)
    have he : (fun u : ℝ => c * (1 - u)) = (fun _ : ℝ => c) - fun u : ℝ => c • id u := by
      funext u; simp [smul_eq_mul]; ring
    rw [he]; exact h1
  exact hlin.congr fun u hu => (h.revenueCurve_eq hu.1 hu.2).symm

/-- For the shifted equal-revenue law `μ` of scale `c` (`IsEqualRevenueLaw μ c`), the right
limit at quantile `0` of the raw revenue curve is `c`: `limitAtZero (revenueCurve μ) = c`. -/
theorem limitAtZero_revenueCurve : limitAtZero (revenueCurve μ) = c := by
  have := h.isProbabilityMeasure
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve μ x := fun x hx =>
    revenueCurve_nonneg_of_mem_Ioc h.measure_Iio_zero hx
  have hlim1 : Tendsto (revenueCurve μ) (𝓝[>] 0) (𝓝 (limitAtZero (revenueCurve μ))) :=
    tendsto_limitAtZero h.isRegular hnn
  have hlim2 : Tendsto (revenueCurve μ) (𝓝[>] 0) (𝓝 c) := by
    have hlin : Tendsto (fun u : ℝ => c * (1 - u)) (𝓝[>] 0) (𝓝 c) := by
      have hc : Continuous (fun u : ℝ => c * (1 - u)) :=
        continuous_const.mul (continuous_const.sub continuous_id)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine hlin.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    exact (h.revenueCurve_eq hu.1 hu.2.le).symm
  exact tendsto_nhds_unique hlim1 hlim2

/-- For the shifted equal-revenue law `μ` of scale `c` (`IsEqualRevenueLaw μ c`) and `u ∈ (0,
1)`, the right slope of `revenueCurve μ` at `u` is `-c`. -/
theorem rightSlope_revenueCurve {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    rightSlope (revenueCurve μ) u = -c := by
  unfold rightSlope
  have hderiv : HasDerivWithinAt (fun x : ℝ => c * (1 - x)) (-c) (Ioi u) u := by
    have hd := ((hasDerivAt_id u).const_sub (1 : ℝ)).const_mul c
    simpa using hd.hasDerivWithinAt
  have heq : revenueCurve μ =ᶠ[𝓝[>] u] fun x => c * (1 - x) := by
    filter_upwards [Ioo_mem_nhdsGT hu1] with x hx
    exact h.revenueCurve_eq (hu0.trans hx.1) hx.2.le
  exact (hderiv.congr_of_eventuallyEq heq (h.revenueCurve_eq hu0 hu1.le)).derivWithin
    (uniqueDiffWithinAt_Ioi u)

/-- **Single-agent payment upper bound (carrier form).** For the shifted equal-revenue law `μ`
of scale `c` (`IsEqualRevenueLaw μ c`) and a full-measure carrier `S`, every carrier-truthful,
carrier-IR single-agent mechanism with `Q ∈ [0, 1]` on `S` and integrable `P` earns at most `c`. -/
theorem integral_payment_le_support {S : Set ℝ} (hS : μ Sᶜ = 0) {Q P : ℝ → ℝ}
    (hIC : ∀ s ∈ S, ∀ t ∈ S, t * Q s - P s ≤ truthfulUtility Q P t)
    (hQ : ∀ t ∈ S, Q t ∈ Icc (0 : ℝ) 1) (hIR : ∀ t ∈ S, 0 ≤ truthfulUtility Q P t)
    (hP : Integrable P μ) :
    ∫ t, P t ∂μ ≤ c := by
  have := h.isProbabilityMeasure
  have hbound := integral_payment_le_virtualRevenue_support h.measure_Iio_zero h.isRegular hS
    hIC hQ hIR hP
  rw [h.limitAtZero_revenueCurve] at hbound
  have haeS : ∀ᵐ t ∂μ, t ∈ S := ae_iff.2 hS
  have htop : topAlloc μ Q ≤ 1 := topAlloc_le_of_ae h.measure_Iio_zero zero_le_one
    (haeS.mono fun t ht => (hQ t ht).2)
  have hneg : ∫ u in Ioc (0 : ℝ) 1, rightSlope (revenueCurve μ) u * quantileAlloc μ Q u ≤ 0 := by
    have hne : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)), u ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hvol : ∀ᵐ (u : ℝ) ∂volume, u ≠ 1 := by rw [ae_iff]; simp
      exact hvol.mono fun u hu _ => hu
    have hle : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        rightSlope (revenueCurve μ) u * quantileAlloc μ Q u ≤ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with u hu hne1
      rw [h.rightSlope_revenueCurve hu.1 (lt_of_le_of_ne hu.2 hne1)]
      have hX0 := (quantileAlloc_mem_Icc μ Q u).1
      nlinarith [h.c_pos]
    exact integral_nonpos_of_ae hle
  nlinarith [h.c_pos]

/-- **Single-agent payment upper bound (almost-everywhere form).** For the shifted equal-revenue
law `μ` of scale `c` (`IsEqualRevenueLaw μ c`), suppose that for `μ`-almost every type `t`,
truthful reporting dominates every nonnegative report, `Q t ∈ [0, 1]` and truthful utility is
nonnegative, and that `P` is integrable. Then the expected payment `∫ P ∂μ` is at most `c`. -/
theorem integral_payment_le_ae {Q P : ℝ → ℝ}
    (hIC : ∀ᵐ t ∂μ, ∀ s, 0 ≤ s → t * Q s - P s ≤ truthfulUtility Q P t)
    (hQ : ∀ᵐ t ∂μ, Q t ∈ Icc (0 : ℝ) 1) (hIR : ∀ᵐ t ∂μ, 0 ≤ truthfulUtility Q P t)
    (hP : Integrable P μ) :
    ∫ t, P t ∂μ ≤ c := by
  have := h.isProbabilityMeasure
  have hpos : ∀ᵐ t ∂μ, 0 ≤ t := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact h.measure_Iio_zero
  set S : Set ℝ := {t | 0 ≤ t ∧ (∀ s, 0 ≤ s → t * Q s - P s ≤ truthfulUtility Q P t) ∧
    Q t ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ truthfulUtility Q P t} with hSdef
  have hS : μ Sᶜ = 0 := by
    have : ∀ᵐ t ∂μ, t ∈ S := by
      filter_upwards [hpos, hIC, hQ, hIR] with t h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    exact ae_iff.1 this
  exact h.integral_payment_le_support hS (fun s hs t ht => ht.2.1 s hs.1)
    (fun t ht => ht.2.2.1) (fun t ht => ht.2.2.2) hP

/-- **One buyer: every mechanism earns strictly less than `c` (carrier form).** For a single
buyer whose law is the shifted equal-revenue law of scale `c > 0`, let `S` carry the law. Every
mechanism with allocation `Q ∈ [0, 1]` on `S` (possibly randomized), incentive compatible for types
and reports in `S`, individually rational on `S` and with integrable payment `P` earns strictly
less than `c`. No measurability of `Q` is assumed.

From the virtual-revenue bound, expected payment is at most `c X₀ - c ∫_{(0, 1]} X`, with
quantile allocation `X` and `X₀ ≤ 1` the measure of the levels exceeded with positive probability.
If `X` vanishes on `(0, 1]`, then `X₀ = 0` and the payment is at most `0`. Otherwise
`X(q₀) > 0` for some `q₀ ∈ (0, 1]`; since `X` is nonincreasing, `∫_{(0, 1]} X ≥ q₀ X(q₀) > 0`.

This is a statement about one buyer, not a nonattainment claim for the finite triangular
buyers in Jin et al., Lemma 1. -/
theorem integral_payment_lt_support {S : Set ℝ} (hS : μ Sᶜ = 0) {Q P : ℝ → ℝ}
    (hIC : ∀ s ∈ S, ∀ t ∈ S, t * Q s - P s ≤ truthfulUtility Q P t)
    (hQ : ∀ t ∈ S, Q t ∈ Icc (0 : ℝ) 1) (hIR : ∀ t ∈ S, 0 ≤ truthfulUtility Q P t)
    (hP : Integrable P μ) :
    ∫ t, P t ∂μ < c := by
  have := h.isProbabilityMeasure
  have hc := h.c_pos
  have hbound := integral_payment_le_virtualRevenue_support h.measure_Iio_zero h.isRegular hS
    hIC hQ hIR hP
  rw [h.limitAtZero_revenueCurve] at hbound
  have haeS : ∀ᵐ t ∂μ, t ∈ S := ae_iff.2 hS
  have htop : topAlloc μ Q ≤ 1 := topAlloc_le_of_ae h.measure_Iio_zero zero_le_one
    (haeS.mono fun t ht => (hQ t ht).2)
  have hslope : ∫ u in Ioc (0 : ℝ) 1, rightSlope (revenueCurve μ) u * quantileAlloc μ Q u =
      -c * ∫ u in Ioc (0 : ℝ) 1, quantileAlloc μ Q u := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)), u ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hvol : ∀ᵐ (u : ℝ) ∂volume, u ≠ 1 := by rw [ae_iff]; simp
      exact hvol.mono fun u hu _ => hu
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with u hu hne1
    rw [h.rightSlope_revenueCurve hu.1 (lt_of_le_of_ne hu.2 hne1)]
  rw [hslope] at hbound
  have hX0 : 0 ≤ ∫ u in Ioc (0 : ℝ) 1, quantileAlloc μ Q u :=
    setIntegral_nonneg measurableSet_Ioc fun u _ => (quantileAlloc_mem_Icc μ Q u).1
  by_cases hex : ∃ q ∈ Ioc (0 : ℝ) 1, 0 < quantileAlloc μ Q q
  · obtain ⟨q₀, hq₀, hXq⟩ := hex
    have hint : IntegrableOn (quantileAlloc μ Q) (Ioc (0 : ℝ) 1) :=
      (((antitone_quantileAlloc μ Q).antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hsub : Ioc (0 : ℝ) q₀ ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hq₀.2
    have hlow : q₀ * quantileAlloc μ Q q₀ ≤ ∫ u in Ioc (0 : ℝ) 1, quantileAlloc μ Q u :=
      calc q₀ * quantileAlloc μ Q q₀
          = ∫ _ in Ioc (0 : ℝ) q₀, quantileAlloc μ Q q₀ := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hq₀.1.le]
        _ ≤ ∫ u in Ioc (0 : ℝ) q₀, quantileAlloc μ Q u :=
            setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
              (hint.mono_set hsub) measurableSet_Ioc fun u hu => antitone_quantileAlloc μ Q hu.2
        _ ≤ ∫ u in Ioc (0 : ℝ) 1, quantileAlloc μ Q u :=
            setIntegral_mono_set hint
              (Filter.Eventually.of_forall fun u => (quantileAlloc_mem_Icc μ Q u).1)
              (Filter.Eventually.of_forall fun _ hx => hsub hx)
    nlinarith [mul_le_mul_of_nonneg_left htop hc.le, mul_le_mul_of_nonneg_left hlow hc.le,
      mul_pos hc (mul_pos hq₀.1 hXq)]
  · push Not at hex
    have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    have hn : ∀ n : ℕ,
        volume.restrict (Ioc (0 : ℝ) 1) {u | 1 / ((n : ℝ) + 1) < levelProb μ Q u} = 0 := by
      intro n
      have hq : 1 / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 :=
        ⟨by positivity, by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
      have h0 : quantileAlloc μ Q (1 / ((n : ℝ) + 1)) = 0 :=
        le_antisymm (hex _ hq) (quantileAlloc_mem_Icc μ Q _).1
      rw [quantileAlloc, measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top _ _)
    have hU : {u | 0 < levelProb μ Q u} =
        ⋃ n : ℕ, {u | 1 / ((n : ℝ) + 1) < levelProb μ Q u} := by
      ext u
      simp only [Set.mem_ofPred_eq, mem_iUnion]
      exact ⟨fun hu => exists_nat_one_div_lt hu, fun ⟨n, hn⟩ => lt_trans (by positivity) hn⟩
    have htop0 : topAlloc μ Q = 0 := by
      rw [topAlloc, measureReal_def, hU, measure_iUnion_null hn, ENNReal.toReal_zero]
    rw [htop0, mul_zero, zero_add] at hbound
    nlinarith [mul_nonneg hc.le hX0]

/-- **Strict bound for one buyer, almost-everywhere form.** Let `μ` be the shifted equal-revenue
law of scale `c > 0`, with acceptance probability `c / (p + c)` at `p ≥ 0`. Suppose `P` is
integrable and, for `μ`-almost every true type, truthful reporting dominates every nonnegative
report, `Q` is in `[0, 1]`, and truthful utility is nonnegative. Then the expected payment is
strictly below `c`, even for randomized allocations. -/
theorem integral_payment_lt_ae {Q P : ℝ → ℝ}
    (hIC : ∀ᵐ t ∂μ, ∀ s, 0 ≤ s → t * Q s - P s ≤ truthfulUtility Q P t)
    (hQ : ∀ᵐ t ∂μ, Q t ∈ Icc (0 : ℝ) 1) (hIR : ∀ᵐ t ∂μ, 0 ≤ truthfulUtility Q P t)
    (hP : Integrable P μ) :
    ∫ t, P t ∂μ < c := by
  have hpos : ∀ᵐ t ∂μ, 0 ≤ t := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact h.measure_Iio_zero
  set S : Set ℝ := {t | 0 ≤ t ∧ (∀ s, 0 ≤ s → t * Q s - P s ≤ truthfulUtility Q P t) ∧
    Q t ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ truthfulUtility Q P t} with hSdef
  have hS : μ Sᶜ = 0 := by
    have : ∀ᵐ t ∂μ, t ∈ S := by
      filter_upwards [hpos, hIC, hQ, hIR] with t h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    exact ae_iff.1 this
  exact h.integral_payment_lt_support hS (fun s hs t ht => ht.2.1 s hs.1)
    (fun t ht => ht.2.2.1) (fun t ht => ht.2.2.2) hP

omit h in
/-- Posting the price `p ≥ 0` earns `p * acceptProb μ p`. -/
private theorem integral_postedPrice (p : ℝ) :
    ∫ t, (Ici p).indicator (fun _ => p) t ∂μ = p * acceptProb μ p := by
  rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, acceptProb, mul_comm]

private theorem integrable_postedPrice (p : ℝ) :
    Integrable ((Ici p).indicator fun _ => p) μ := by
  have := h.isProbabilityMeasure
  exact (integrable_const p).indicator measurableSet_Ici

/-- If `b` bounds every posted-price revenue `p * acceptProb μ p` with `p ≥ 0`, then `c ≤ b`. -/
private theorem le_of_postedRevenue_le {b : ℝ} (hb : ∀ p, 0 ≤ p → p * acceptProb μ p ≤ b) :
    c ≤ b :=
  le_of_tendsto h.tendsto_postedRevenue_atTop ((eventually_ge_atTop 0).mono hb)

/-- **Revenue supremum on a carrier.** For the shifted equal-revenue law `μ` of scale `c > 0`
(`IsEqualRevenueLaw μ c`), consider mechanisms with integrable payments and some full-measure
carrier on which the allocation lies in `[0, 1]`, truthful types weakly prefer truth to every
report in the carrier, and truthful utility is nonnegative. Expected payments have least upper
bound `c`. -/
theorem isLUB_integral_payment_support :
    IsLUB {R | ∃ (S : Set ℝ) (Q P : ℝ → ℝ), μ Sᶜ = 0 ∧
        (∀ s ∈ S, ∀ t ∈ S, t * Q s - P s ≤ truthfulUtility Q P t) ∧
        (∀ t ∈ S, Q t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ∈ S, 0 ≤ truthfulUtility Q P t) ∧
        Integrable P μ ∧ ∫ t, P t ∂μ = R} c := by
  refine ⟨?_, fun b hb => h.le_of_postedRevenue_le fun p _ => hb ?_⟩
  · rintro _ ⟨S, Q, P, hS, hIC, hQ, hIR, hP, rfl⟩
    exact (h.integral_payment_lt_support hS hIC hQ hIR hP).le
  · exact ⟨univ, _, _, by simp, fun s _ t _ => postedPrice_ic p s t,
      fun t _ => postedPrice_mem p t, fun t _ => postedPrice_ir t, h.integrable_postedPrice p,
      integral_postedPrice (μ := μ) p⟩

/-- **Revenue supremum with almost-everywhere incentives.** For the shifted equal-revenue law
`μ` of scale `c > 0` (`IsEqualRevenueLaw μ c`), consider mechanisms with integrable payments,
allocation in `[0, 1]` and nonnegative truthful utility almost everywhere, and truthfulness for
almost every type against every nonnegative report. Expected payments have least upper bound
`c`. -/
theorem isLUB_integral_payment_ae :
    IsLUB {R | ∃ Q P : ℝ → ℝ,
        (∀ᵐ t ∂μ, ∀ s, 0 ≤ s → t * Q s - P s ≤ truthfulUtility Q P t) ∧
        (∀ᵐ t ∂μ, Q t ∈ Icc (0 : ℝ) 1) ∧ (∀ᵐ t ∂μ, 0 ≤ truthfulUtility Q P t) ∧
        Integrable P μ ∧ ∫ t, P t ∂μ = R} c := by
  refine ⟨?_, fun b hb => h.le_of_postedRevenue_le fun p _ => hb ?_⟩
  · rintro _ ⟨Q, P, hIC, hQ, hIR, hP, rfl⟩
    exact (h.integral_payment_lt_ae hIC hQ hIR hP).le
  · exact ⟨_, _, Filter.Eventually.of_forall fun t s _ => postedPrice_ic p s t,
      Filter.Eventually.of_forall fun t => postedPrice_mem p t,
      Filter.Eventually.of_forall fun t => postedPrice_ir t, h.integrable_postedPrice p,
      integral_postedPrice (μ := μ) p⟩

end IsEqualRevenueLaw

/-! ### Multi-bidder extension: one equal-revenue buyer plus `n` finite triangular buyers -/

/-- Permutation of `Fin (n + 1)` that offers buyer `0` first and then buyers `i.succ` in order
`σ`. -/
def consOrder {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 fun k => (σ k).succ
  invFun := Fin.cases 0 fun k => (σ.symm k).succ
  left_inv x := by
    refine Fin.cases ?_ (fun k => ?_) x <;> simp
  right_inv x := by
    refine Fin.cases ?_ (fun k => ?_) x <;> simp

/-- `consOrder σ` sends `0` to `0`. -/
@[simp] theorem consOrder_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : consOrder σ 0 = 0 := rfl

/-- `consOrder σ` sends `k.succ` to `(σ k).succ`. -/
@[simp] theorem consOrder_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    consOrder σ k.succ = (σ k).succ := rfl

/-- The inverse of `consOrder σ` sends `0` to `0`. -/
@[simp] theorem consOrder_symm_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (consOrder σ).symm 0 = 0 := rfl

/-- The inverse of `consOrder σ` sends `k.succ` to `(σ.symm k).succ`. -/
@[simp] theorem consOrder_symm_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (consOrder σ).symm k.succ = (σ.symm k).succ := rfl

private theorem isProbabilityMeasure_finCons {n : ℕ} (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (j : Fin (n + 1)) :
    IsProbabilityMeasure ((Fin.cons μ₀ ν : Fin (n + 1) → Measure ℝ) j) :=
  Fin.cases (motive := fun j => IsProbabilityMeasure ((Fin.cons μ₀ ν : Fin (n + 1) → Measure ℝ) j))
    (by simpa using (inferInstance : IsProbabilityMeasure μ₀))
    (fun i => by simpa using (inferInstance : IsProbabilityMeasure (ν i))) j

/-- Dropping coordinate `0` preserves `Measure.pi (Fin.cons μ₀ ν) → Measure.pi ν`. -/
private theorem measurePreserving_tail_pi {n : ℕ} (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun (t : Fin (n + 1) → ℝ) (i : Fin n) => t i.succ)
      (Measure.pi (Fin.cons μ₀ ν)) (Measure.pi ν) := by
  have : ∀ j, IsProbabilityMeasure ((Fin.cons μ₀ ν : Fin (n + 1) → Measure ℝ) j) :=
    isProbabilityMeasure_finCons μ₀ ν
  have hmeas : Measurable (fun (t : Fin (n + 1) → ℝ) (i : Fin n) => t i.succ) :=
    Measurable.of_eval fun i => measurable_pi_apply i.succ
  refine ⟨hmeas, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (t : Fin (n + 1) → ℝ) (i : Fin n) => t i.succ) ⁻¹' (univ.pi s) =
      univ.pi (Fin.cons univ s) := by
    ext t
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro h j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · simpa using h i
    · intro h i
      simpa using h i.succ
  rw [hpre, Measure.pi_pi, Fin.prod_univ_succ]
  simp

/-- **Upper bound with one independent equal-revenue buyer plus `n` finite triangular / point-mass
buyers (support-admissible form).** Let `μ₀` be a shifted equal-revenue law of scale `c`, let each
`ν i` be a finite-parameter triangular or point-mass law with top value `v i` and top-atom
probability `q i`, and let `σ` be an order of these buyers with `v ∘ σ` nonincreasing. Then every
mechanism that is `IsSupportAdmissible` on carriers `S` under `Fin.cons μ₀ ν` has expected total
payment at most `c + sequentialPostedPriceRevenue ν σ v`. -/
theorem integral_sum_payment_le_equalRevenue_add_descendingSPM_support {n : ℕ}
    {μ₀ : Measure ℝ} {c : ℝ} (h₀ : IsEqualRevenueLaw μ₀ c)
    (ν : Fin n → Measure ℝ) {v q : Fin n → ℝ}
    (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ))
    {S : Fin (n + 1) → Set ℝ} {p x : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hM : IsSupportAdmissible (Fin.cons μ₀ ν) S p x) :
    ∫ t, ∑ j, x t j ∂(Measure.pi (Fin.cons μ₀ ν)) ≤
      c + sequentialPostedPriceRevenue ν σ v := by
  have : IsProbabilityMeasure μ₀ := h₀.isProbabilityMeasure
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => (h i).isProbabilityMeasure
  have : ∀ j, IsProbabilityMeasure ((Fin.cons μ₀ ν : Fin (n + 1) → Measure ℝ) j) :=
    isProbabilityMeasure_finCons μ₀ ν
  have hbuyer0 : ∫ t, x t 0 ∂(Measure.pi (Fin.cons μ₀ ν)) ≤ c := by
    rw [SingleParameter.integral_eq_integral_integral_update (Fin.cons μ₀ ν) 0
      (hM.integrable_pay 0)]
    exact h₀.integral_payment_le_support (hM.carrier 0) (hM.bic_support 0)
      (fun s _ => ExAnteRelaxation.interimAlloc_mem_Icc (Fin.cons μ₀ ν)
        hM.measurable_alloc hM.alloc_mem_Icc 0 s)
      (hM.ir_support 0)
      (ExAnteRelaxation.integrable_integral_update (Fin.cons μ₀ ν) 0 (hM.integrable_pay 0))
  have hper : ∀ i : Fin n, ∫ t, x t i.succ ∂(Measure.pi (Fin.cons μ₀ ν)) ≤
      ∫ t, (if v i ≤ t i.succ then v i else 0) * p t i.succ ∂(Measure.pi (Fin.cons μ₀ ν)) := by
    intro i
    have hi : IsFiniteTriangularLawWith ((Fin.cons μ₀ ν : Fin (n + 1) → Measure ℝ) i.succ)
        (v i) (q i) := by
      simpa using h i
    rw [← top_mul_interimAlloc_eq_integral (Fin.cons μ₀ ν) hi (hM.measurable_alloc i.succ)
      (fun t => hM.alloc_mem_Icc t i.succ)]
    rw [SingleParameter.integral_eq_integral_integral_update (Fin.cons μ₀ ν) i.succ
      (hM.integrable_pay i.succ)]
    exact integral_payment_le_top_of_isFiniteTriangularLawWith_support hi (hM.carrier i.succ)
      (hM.bic_support i.succ)
      (fun s _ => ExAnteRelaxation.interimAlloc_mem_Icc (Fin.cons μ₀ ν)
        hM.measurable_alloc hM.alloc_mem_Icc i.succ s)
      (hM.ir_support i.succ)
      (ExAnteRelaxation.integrable_integral_update (Fin.cons μ₀ ν) i.succ
        (hM.integrable_pay i.succ))
  have htop_int : ∀ i : Fin n,
      Integrable (fun t : Fin (n + 1) → ℝ => (if v i ≤ t i.succ then v i else 0) * p t i.succ)
        (Measure.pi (Fin.cons μ₀ ν)) := fun i => by
    have hmeas : Measurable fun t : Fin (n + 1) → ℝ =>
        (if v i ≤ t i.succ then v i else 0) * p t i.succ :=
      (Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i.succ))
        measurable_const measurable_const).mul (hM.measurable_alloc i.succ)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (v i) (ae_of_all _ fun t => ?_)
    have hvi := (h i).v_nonneg
    have hpi := hM.alloc_mem_Icc t i.succ
    split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg hvi hpi.1)]
      exact mul_le_of_le_one_right hvi hpi.2
    · simpa using hvi
  have hmp := measurePreserving_tail_pi μ₀ ν
  have hspm_comp_int : Integrable
      (fun t : Fin (n + 1) → ℝ =>
        ∑ i : Fin n, (sequentialPostedPrice σ v).pay (fun j => t j.succ) i)
      (Measure.pi (Fin.cons μ₀ ν)) :=
    hmp.integrable_comp_of_integrable (integrable_sum_pay_sequentialPostedPrice ν σ v)
  have hspm_eq :
      ∫ t : Fin (n + 1) → ℝ,
          (∑ i : Fin n, (sequentialPostedPrice σ v).pay (fun j : Fin n => t j.succ) i)
          ∂(Measure.pi (Fin.cons μ₀ ν)) =
        sequentialPostedPriceRevenue ν σ v := by
    set g : (Fin n → ℝ) → ℝ := fun b => ∑ i, (sequentialPostedPrice σ v).pay b i
    have hg : AEStronglyMeasurable g (Measure.pi ν) :=
      (Finset.measurable_sum _ fun i _ =>
        measurable_sequentialPostedPrice_pay σ v i).aestronglyMeasurable
    have hmap : ∫ b, g b ∂(Measure.pi ν) =
        ∫ t : Fin (n + 1) → ℝ, g (fun j : Fin n => t j.succ) ∂(Measure.pi (Fin.cons μ₀ ν)) := by
      conv_lhs => rw [← hmp.map_eq]
      rw [integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)]
    exact hmap.symm
  have hrest : ∑ i : Fin n, ∫ t, x t i.succ ∂(Measure.pi (Fin.cons μ₀ ν)) ≤
      sequentialPostedPriceRevenue ν σ v := by
    calc ∑ i : Fin n, ∫ t, x t i.succ ∂(Measure.pi (Fin.cons μ₀ ν))
        ≤ ∑ i : Fin n, ∫ t, (if v i ≤ t i.succ then v i else 0) * p t i.succ
            ∂(Measure.pi (Fin.cons μ₀ ν)) := Finset.sum_le_sum fun i _ => hper i
      _ = ∫ t, ∑ i : Fin n, (if v i ≤ t i.succ then v i else 0) * p t i.succ
            ∂(Measure.pi (Fin.cons μ₀ ν)) := (integral_finsetSum _ fun i _ => htop_int i).symm
      _ ≤ ∫ t : Fin (n + 1) → ℝ,
            (∑ i : Fin n, (sequentialPostedPrice σ v).pay (fun j : Fin n => t j.succ) i)
            ∂(Measure.pi (Fin.cons μ₀ ν)) := by
          refine integral_mono (integrable_finsetSum _ fun i _ => htop_int i)
            hspm_comp_int fun t => ?_
          have hsum_le : ∑ i : Fin n, p t i.succ ≤ 1 := by
            have htot := hM.alloc_sum_le_one t
            rw [Fin.sum_univ_succ] at htot
            linarith [hM.alloc_nonneg t 0]
          exact sum_topIndicator_mul_le_descendingSPM (fun i => (h i).v_nonneg) hdesc
            (fun i => hM.alloc_nonneg t i.succ) hsum_le
      _ = sequentialPostedPriceRevenue ν σ v := hspm_eq
  rw [integral_finsetSum _ fun j _ => hM.integrable_pay j, Fin.sum_univ_succ]
  linarith

/-- **Upper bound with one independent equal-revenue buyer plus `n` finite triangular / point-mass
buyers (`IsBayesianAdmissible` form).** Let `μ₀` be a shifted equal-revenue law of scale `c`, let
each `ν i` be a finite-parameter triangular or point-mass law with top value `v i` and top-atom
probability `q i`, and let `σ` be an order of these buyers with `v ∘ σ` nonincreasing. Then every
`IsBayesianAdmissible` mechanism under `Fin.cons μ₀ ν` has expected total payment at most
`c + sequentialPostedPriceRevenue ν σ v`. -/
theorem integral_sum_payment_le_equalRevenue_add_descendingSPM {n : ℕ}
    {μ₀ : Measure ℝ} {c : ℝ} (h₀ : IsEqualRevenueLaw μ₀ c)
    (ν : Fin n → Measure ℝ) {v q : Fin n → ℝ}
    (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ))
    {p x : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hM : IsBayesianAdmissible (Fin.cons μ₀ ν) p x) :
    ∫ t, ∑ j, x t j ∂(Measure.pi (Fin.cons μ₀ ν)) ≤
      c + sequentialPostedPriceRevenue ν σ v := by
  have h0cons : ∀ j : Fin (n + 1), ((Fin.cons μ₀ ν : Fin (n + 1) → Measure ℝ) j) (Iio 0) = 0 :=
    Fin.cases (motive := fun j => ((Fin.cons μ₀ ν : Fin (n + 1) → Measure ℝ) j) (Iio 0) = 0)
      h₀.measure_Iio_zero fun i => (h i).measure_Iio_zero
  obtain ⟨S, hS⟩ := hM.exists_isSupportAdmissible h0cons
  exact integral_sum_payment_le_equalRevenue_add_descendingSPM_support h₀ ν h hdesc hS

/-- **Closed form of the upper bound.** Let `μ₀` be a shifted equal-revenue law of scale `c`, let
each `ν i` be a finite-parameter triangular or point-mass law with top value `v i` and top-atom
probability `q i`, and let `σ` be an order of these buyers with `v ∘ σ` nonincreasing. Then every
`IsBayesianAdmissible` mechanism under `Fin.cons μ₀ ν` has expected total payment at most
`c + ∑ k, v (σ k) * q (σ k) * ∏ j < k, (1 - q (σ j))`. -/
theorem integral_sum_payment_le_equalRevenue_add_sum {n : ℕ}
    {μ₀ : Measure ℝ} {c : ℝ} (h₀ : IsEqualRevenueLaw μ₀ c)
    (ν : Fin n → Measure ℝ) {v q : Fin n → ℝ}
    (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ))
    {p x : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hM : IsBayesianAdmissible (Fin.cons μ₀ ν) p x) :
    ∫ t, ∑ j, x t j ∂(Measure.pi (Fin.cons μ₀ ν)) ≤
      c + ∑ k : Fin n, v (σ k) * q (σ k) * ∏ j ∈ Finset.univ.filter (· < k), (1 - q (σ j)) := by
  rw [← sequentialPostedPriceRevenue_finiteTriangular ν h σ]
  exact integral_sum_payment_le_equalRevenue_add_descendingSPM h₀ ν h hdesc hM

/-- **Closed form for buyers already in nonincreasing order, in `ℝ≥0∞`.** Let `μ₀` be a shifted
equal-revenue law of scale `c` and each `ν i` a finite-parameter triangular or point-mass law with
top value `v i` and top-atom probability `q i`, with `v` nonincreasing. Then every
`IsBayesianAdmissible` mechanism under `Fin.cons μ₀ ν` satisfies
`ENNReal.ofReal R ≤ ENNReal.ofReal B`, where `R` is its expected total payment and
`B = c + ∑ i, v i * q i * ∏ j < i, (1 - q j)`. -/
theorem ofReal_integral_sum_payment_le_equalRevenue_add_sum_one {n : ℕ}
    {μ₀ : Measure ℝ} {c : ℝ} (h₀ : IsEqualRevenueLaw μ₀ c)
    (ν : Fin n → Measure ℝ) {v q : Fin n → ℝ}
    (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i)) (hdesc : Antitone v)
    {p x : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hM : IsBayesianAdmissible (Fin.cons μ₀ ν) p x) :
    ENNReal.ofReal (∫ t, ∑ j, x t j ∂(Measure.pi (Fin.cons μ₀ ν))) ≤
      ENNReal.ofReal
        (c + ∑ i : Fin n, v i * q i * ∏ j ∈ Finset.univ.filter (· < i), (1 - q j)) := by
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using integral_sum_payment_le_equalRevenue_add_sum h₀ ν h (σ := 1) hdesc hM

/-- **Exact revenue of finite-price sequential offers with an equal-revenue buyer first.** Let
`μ₀` be a shifted equal-revenue law of scale `c`, let each `ν i` be a probability measure, and
let `σ` be any order, `v` any prices and `H ≥ 0`. Offering buyer `0` the price `H` first and then
the buyers `i.succ` the prices `v i` in order `σ` earns
`(H / (H + c)) * (c + sequentialPostedPriceRevenue ν σ v)` under `Fin.cons μ₀ ν`. -/
theorem sequentialPostedPriceRevenue_equalRevenue_cons {n : ℕ}
    {μ₀ : Measure ℝ} {c : ℝ} (h₀ : IsEqualRevenueLaw μ₀ c)
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    sequentialPostedPriceRevenue (Fin.cons μ₀ ν) (consOrder σ) (Fin.cons H v) =
      H / (H + c) * (c + sequentialPostedPriceRevenue ν σ v) := by
  have : IsProbabilityMeasure μ₀ := h₀.isProbabilityMeasure
  have : ∀ j, IsProbabilityMeasure ((Fin.cons μ₀ ν : Fin (n + 1) → Measure ℝ) j) :=
    isProbabilityMeasure_finCons μ₀ ν
  have hc := h₀.c_pos
  have hden : 0 < H + c := by linarith
  have hIioH : μ₀.real (Iio H) = H / (H + c) := by
    rw [real_Iio_eq_one_sub_acceptProb, h₀.acceptProb_eq H hH]
    field_simp
    ring
  rw [sequentialPostedPriceRevenue_eq, sequentialPostedPriceRevenue_eq, Fin.sum_univ_succ]
  set ν' : Fin (n + 1) → Measure ℝ := Fin.cons μ₀ ν with hν'
  set v' : Fin (n + 1) → ℝ := Fin.cons H v with hv'
  have hfilt0 : Finset.univ.filter (fun j : Fin (n + 1) =>
      (consOrder σ).symm j < (consOrder σ).symm 0) = ∅ := by
    ext j
    simp
  have hterm0 : v' 0 * ((ν' 0).real (Ici (v' 0)) *
      ∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) =>
        (consOrder σ).symm j < (consOrder σ).symm 0),
        (ν' j).real (Iio (v' j))) = H / (H + c) * c := by
    rw [hfilt0, Finset.prod_empty, mul_one]
    simp only [hν', hv', Fin.cons_zero]
    change H * acceptProb μ₀ H = H / (H + c) * c
    rw [h₀.acceptProb_eq H hH]
    ring
  have hterm_succ : ∀ i : Fin n,
      v' i.succ * ((ν' i.succ).real (Ici (v' i.succ)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin (n + 1) =>
          (consOrder σ).symm j < (consOrder σ).symm i.succ),
          (ν' j).real (Iio (v' j))) =
      H / (H + c) * (v i * ((ν i).real (Ici (v i)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => σ.symm j < σ.symm i),
          (ν j).real (Iio (v j)))) := by
    intro i
    set S := Finset.univ.filter (fun j : Fin (n + 1) =>
      (consOrder σ).symm j < (consOrder σ).symm i.succ) with hS
    have h0mem : (0 : Fin (n + 1)) ∈ S := by
      rw [hS, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp⟩
    have hprod_split :
        ∏ j ∈ S, (ν' j).real (Iio (v' j)) =
          μ₀.real (Iio H) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin n => σ.symm j < σ.symm i),
              (ν j).real (Iio (v j)) := by
      rw [← Finset.mul_prod_erase _ _ h0mem]
      simp only [hν', hv', Fin.cons_zero]
      congr 1
      refine Finset.prod_bij (fun j hj => j.pred (Finset.ne_of_mem_erase hj)) ?_ ?_ ?_ ?_
      · intro j hj
        have hne := Finset.ne_of_mem_erase hj
        have hmem := Finset.mem_of_mem_erase hj
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne
        simpa using hmem
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Finset.ne_of_mem_erase hj₁
        have h2 := Finset.ne_of_mem_erase hj₂
        have := congrArg Fin.succ heq
        simpa [Fin.succ_pred] using this
      · intro k hk
        refine ⟨k.succ, ?_, Fin.pred_succ k⟩
        refine Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k, ?_⟩
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa using hk
      · intro j hj
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Finset.ne_of_mem_erase hj)
        simp
    rw [hprod_split, hIioH]
    simp only [hν', hv', Fin.cons_succ]
    ring
  rw [hterm0]
  simp_rw [hterm_succ]
  rw [← Finset.mul_sum]
  ring

/-- **Finite-price sequential posted prices approach `c + S` within any `ε > 0`.** Let `μ₀` be a
shifted equal-revenue law of scale `c`, let each `ν i` be a finite-parameter triangular or
point-mass law with top value `v i` and top-atom probability `q i`, let `σ` be any order, and
write `S = sequentialPostedPriceRevenue ν σ v`. For every `ε > 0` there is `H > 0` such that the
sequential posted-price mechanism offering buyer `0` the price `H` and then the buyers `i.succ`
the prices `v i` in order `σ` is support-admissible on the carriers `[0, ∞)` and
Bayesian-admissible under `Fin.cons μ₀ ν`, and earns at least `c + S - ε`. -/
theorem exists_finitePrice_spm_ge_equalRevenue_add_descendingSPM {n : ℕ}
    {μ₀ : Measure ℝ} {c : ℝ} (h₀ : IsEqualRevenueLaw μ₀ c)
    (ν : Fin n → Measure ℝ) {v q : Fin n → ℝ}
    (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    (σ : Equiv.Perm (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧
      IsSupportAdmissible (Fin.cons μ₀ ν) (fun _ => Ici 0)
        (sequentialPostedPrice (consOrder σ) (Fin.cons H v)).alloc
        (sequentialPostedPrice (consOrder σ) (Fin.cons H v)).pay ∧
      IsBayesianAdmissible (Fin.cons μ₀ ν)
        (sequentialPostedPrice (consOrder σ) (Fin.cons H v)).alloc
        (sequentialPostedPrice (consOrder σ) (Fin.cons H v)).pay ∧
      c + sequentialPostedPriceRevenue ν σ v - ε ≤
        sequentialPostedPriceRevenue (Fin.cons μ₀ ν) (consOrder σ) (Fin.cons H v) := by
  have : IsProbabilityMeasure μ₀ := h₀.isProbabilityMeasure
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => (h i).isProbabilityMeasure
  have : ∀ j, IsProbabilityMeasure ((Fin.cons μ₀ ν : Fin (n + 1) → Measure ℝ) j) :=
    isProbabilityMeasure_finCons μ₀ ν
  set S := sequentialPostedPriceRevenue ν σ v with hS
  have hS0 : 0 ≤ S := sequentialPostedPriceRevenue_nonneg ν σ fun i => (h i).v_nonneg
  have hc := h₀.c_pos
  set H := max 1 (c * (c + S) / ε) with hHdef
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hHge : c * (c + S) / ε ≤ H := le_max_right _ _
  have h0cons : ∀ j : Fin (n + 1), ((Fin.cons μ₀ ν : Fin (n + 1) → Measure ℝ) j) (Iio 0) = 0 :=
    Fin.cases (motive := fun j => ((Fin.cons μ₀ ν : Fin (n + 1) → Measure ℝ) j) (Iio 0) = 0)
      h₀.measure_Iio_zero fun i => (h i).measure_Iio_zero
  have hrcons : ∀ j : Fin (n + 1), 0 ≤ (Fin.cons H v : Fin (n + 1) → ℝ) j :=
    Fin.cases (motive := fun j => 0 ≤ (Fin.cons H v : Fin (n + 1) → ℝ) j)
      hHpos.le fun i => (h i).v_nonneg
  refine ⟨H, hHpos,
    sequentialPostedPrice_isSupportAdmissible (Fin.cons μ₀ ν) h0cons (consOrder σ) hrcons,
    sequentialPostedPrice_isBayesianAdmissible (Fin.cons μ₀ ν) h0cons (consOrder σ) hrcons, ?_⟩
  rw [sequentialPostedPriceRevenue_equalRevenue_cons h₀ ν σ v hHpos.le]
  have hden : 0 < H + c := by linarith
  have hgap : c / (H + c) * (c + S) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have h1 : c * (c + S) ≤ H * ε := (div_le_iff₀ hε).mp hHge
    nlinarith [mul_pos hc hε]
  have hsplit : H / (H + c) * (c + S) = (c + S) - c / (H + c) * (c + S) := by
    field_simp
    ring
  linarith

/-- **Least upper bound over support-admissible mechanisms with an independent shifted equal-revenue
buyer.** Let `μ₀` be a shifted equal-revenue law of scale `c`, let each `ν i` be a finite-parameter
triangular or point-mass law with top value `v i` and top-atom probability `q i`, and let `σ` be an
order of these buyers with `v ∘ σ` nonincreasing. Then the expected total payments of the mechanisms
that are `IsSupportAdmissible` under `Fin.cons μ₀ ν` have least upper bound
`c + sequentialPostedPriceRevenue ν σ v`. -/
theorem isLUB_equalRevenue_cons_supportOptimalRevenue {n : ℕ}
    {μ₀ : Measure ℝ} {c : ℝ} (h₀ : IsEqualRevenueLaw μ₀ c)
    (ν : Fin n → Measure ℝ) {v q : Fin n → ℝ}
    (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ)) :
    IsLUB
      {R | ∃ S p x, IsSupportAdmissible (Fin.cons μ₀ ν) S p x ∧
        ∫ t, ∑ j, x t j ∂(Measure.pi (Fin.cons μ₀ ν)) = R}
      (c + sequentialPostedPriceRevenue ν σ v) := by
  constructor
  · rintro _ ⟨S, p, x, hM, rfl⟩
    exact integral_sum_payment_le_equalRevenue_add_descendingSPM_support h₀ ν h hdesc hM
  · intro b hb
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨H, _, hSupp, _, hge⟩ :=
      exists_finitePrice_spm_ge_equalRevenue_add_descendingSPM h₀ ν h σ (half_pos hε)
    have hmem : sequentialPostedPriceRevenue (Fin.cons μ₀ ν) (consOrder σ) (Fin.cons H v) ≤ b :=
      hb ⟨_, _, _, hSupp, rfl⟩
    linarith

/-- **Least upper bound over `IsBayesianAdmissible` mechanisms with an independent equal-revenue
buyer.** Let `μ₀` be a shifted equal-revenue law of scale `c`, let each `ν i` be a finite-parameter
triangular or point-mass law with top value `v i` and top-atom probability `q i`, and let `σ` be an
order of these buyers with `v ∘ σ` nonincreasing. Then the expected total payments of the
`IsBayesianAdmissible` mechanisms under `Fin.cons μ₀ ν` have least upper bound
`c + sequentialPostedPriceRevenue ν σ v`. -/
theorem isLUB_equalRevenue_cons_optimalRevenue {n : ℕ}
    {μ₀ : Measure ℝ} {c : ℝ} (h₀ : IsEqualRevenueLaw μ₀ c)
    (ν : Fin n → Measure ℝ) {v q : Fin n → ℝ}
    (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ)) :
    IsLUB
      {R | ∃ p x, IsBayesianAdmissible (Fin.cons μ₀ ν) p x ∧
        ∫ t, ∑ j, x t j ∂(Measure.pi (Fin.cons μ₀ ν)) = R}
      (c + sequentialPostedPriceRevenue ν σ v) := by
  constructor
  · rintro _ ⟨p, x, hM, rfl⟩
    exact integral_sum_payment_le_equalRevenue_add_descendingSPM h₀ ν h hdesc hM
  · intro b hb
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨H, _, _, hAdm, hge⟩ :=
      exists_finitePrice_spm_ge_equalRevenue_add_descendingSPM h₀ ν h σ (half_pos hε)
    have hmem : sequentialPostedPriceRevenue (Fin.cons μ₀ ν) (consOrder σ) (Fin.cons H v) ≤ b :=
      hb ⟨_, _, hAdm, rfl⟩
    linarith

/-- **Sequential posted-price benchmark with an independent equal-revenue buyer.** Let `μ₀` be a
shifted equal-revenue law of scale `c`, let each `ν i` be a finite-parameter triangular or
point-mass law with top value `v i` and top-atom probability `q i`, and let `σ` be an order of these
buyers with `v ∘ σ` nonincreasing. Then `sequentialPostedPriceBenchmark (Fin.cons μ₀ ν)` equals
`ENNReal.ofReal (c + sequentialPostedPriceRevenue ν σ v)`. -/
theorem sequentialPostedPriceBenchmark_equalRevenue_cons {n : ℕ}
    {μ₀ : Measure ℝ} {c : ℝ} (h₀ : IsEqualRevenueLaw μ₀ c)
    (ν : Fin n → Measure ℝ) {v q : Fin n → ℝ}
    (h : ∀ i, IsFiniteTriangularLawWith (ν i) (v i) (q i))
    {σ : Equiv.Perm (Fin n)} (hdesc : Antitone (v ∘ σ)) :
    sequentialPostedPriceBenchmark (Fin.cons μ₀ ν) =
      ENNReal.ofReal (c + sequentialPostedPriceRevenue ν σ v) := by
  have : IsProbabilityMeasure μ₀ := h₀.isProbabilityMeasure
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => (h i).isProbabilityMeasure
  have : ∀ j, IsProbabilityMeasure ((Fin.cons μ₀ ν : Fin (n + 1) → Measure ℝ) j) :=
    isProbabilityMeasure_finCons μ₀ ν
  have h0cons : ∀ j : Fin (n + 1), ((Fin.cons μ₀ ν : Fin (n + 1) → Measure ℝ) j) (Iio 0) = 0 :=
    Fin.cases (motive := fun j => ((Fin.cons μ₀ ν : Fin (n + 1) → Measure ℝ) j) (Iio 0) = 0)
      h₀.measure_Iio_zero fun i => (h i).measure_Iio_zero
  have hupper : sequentialPostedPriceBenchmark (Fin.cons μ₀ ν) ≤
      ENNReal.ofReal (c + sequentialPostedPriceRevenue ν σ v) := by
    unfold sequentialPostedPriceBenchmark
    refine iSup₂_le fun ⟨τ, r⟩ ⟨_, hr⟩ => ENNReal.ofReal_le_ofReal ?_
    exact integral_sum_payment_le_equalRevenue_add_descendingSPM h₀ ν h hdesc
      (sequentialPostedPrice_isBayesianAdmissible (Fin.cons μ₀ ν) h0cons τ hr)
  have htop : sequentialPostedPriceBenchmark (Fin.cons μ₀ ν) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  refine le_antisymm hupper ?_
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨H, hHpos, _, _, hge⟩ :=
    exists_finitePrice_spm_ge_equalRevenue_add_descendingSPM h₀ ν h σ (half_pos hε)
  have hle_bench : ENNReal.ofReal
      (sequentialPostedPriceRevenue (Fin.cons μ₀ ν) (consOrder σ) (Fin.cons H v)) ≤
      sequentialPostedPriceBenchmark (Fin.cons μ₀ ν) :=
    (ofReal_sequentialPostedPriceRevenue_le_benchmarkAt (Fin.cons μ₀ ν) (consOrder σ)
      (Fin.cases (motive := fun j => 0 ≤ (Fin.cons H v : Fin (n + 1) → ℝ) j)
        hHpos.le fun i => (h i).v_nonneg)).trans
        (sequentialPostedPriceBenchmarkAt_le _ _)
  have htoReal : sequentialPostedPriceRevenue (Fin.cons μ₀ ν) (consOrder σ) (Fin.cons H v) ≤
      (sequentialPostedPriceBenchmark (Fin.cons μ₀ ν)).toReal := by
    have h0rev : 0 ≤ sequentialPostedPriceRevenue (Fin.cons μ₀ ν) (consOrder σ) (Fin.cons H v) :=
      sequentialPostedPriceRevenue_nonneg _ _
        (Fin.cases (motive := fun j => 0 ≤ (Fin.cons H v : Fin (n + 1) → ℝ) j)
          hHpos.le fun i => (h i).v_nonneg)
    rw [← ENNReal.toReal_ofReal h0rev]
    exact ENNReal.toReal_mono htop hle_bench
  linarith

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
