/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance

import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic

/-!
# Conditional passage-time moments under fast gamma inactivation
-/

@[expose] public section

namespace WantedExt.Biology.FastGammaInactivationMomentsWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Asymptotics

/-- Independent passage time with law `μ` and gamma inactivation with shape `β` and rate `λ`. -/
noncomputable def jointLaw (μ : Measure ℝ≥0∞) (β r : ℝ) : Measure (ℝ≥0∞ × ℝ) :=
  μ.prod (gammaMeasure β r)

/-- The passage time is strictly less than the inactivation time; infinite passages fail. -/
def beatEvent : Set (ℝ≥0∞ × ℝ) :=
  {z | z.1 < ENNReal.ofReal z.2}

/-- The joint law conditioned on successful passage. -/
noncomputable def condLaw (μ : Measure ℝ≥0∞) (β r : ℝ) : Measure (ℝ≥0∞ × ℝ) :=
  (jointLaw μ β r)[|beatEvent]

/-- The real-order conditional passage-time moment, using the finite value on success. -/
noncomputable def condMoment (μ : Measure ℝ≥0∞) (β r m : ℝ) : ℝ :=
  ∫ z, Real.rpow z.1.toReal m ∂condLaw μ β r

/-- The variance of the finite passage-time value under the conditional law. -/
noncomputable def condVariance (μ : Measure ℝ≥0∞) (β r : ℝ) : ℝ :=
  variance (fun z => z.1.toReal) (condLaw μ β r)

end WantedExt.Biology.FastGammaInactivationMomentsWanted
end

namespace WantedExt.Biology.FastGammaInactivationMomentsWanted

open MeasureTheory ProbabilityTheory Filter Set Real Topology
open scoped ENNReal Asymptotics

private abbrev Z := ℝ≥0∞ × ℝ
private noncomputable abbrev F (μ : Measure ℝ≥0∞) (t : ℝ) := μ.real (Iic (ENNReal.ofReal t))
private abbrev Short (μ : Measure ℝ≥0∞) (C : ℝ) :=
  Tendsto (fun t : ℝ => t * log (F μ t)) (𝓝[>] 0) (𝓝 (-C))

variable {μ : Measure ℝ≥0∞} [IsProbabilityMeasure μ] {C β : ℝ}

omit [IsProbabilityMeasure μ] in
private lemma cdf_bounds (h : Short μ C) {a b : ℝ} (ha : 0 < a) (hac : a < C) (hbc : C < b) :
    ∀ᶠ t in 𝓝[>] 0, exp (-b / t) ≤ F μ t ∧ F μ t ≤ exp (-a / t) := by
  filter_upwards [h.eventually (Ioo_mem_nhds (neg_lt_neg hbc) (neg_lt_neg hac)),
    self_mem_nhdsWithin] with t h' ht
  have ht' : 0 < t := ht
  have pos : 0 < F μ t := by
    apply lt_of_le_of_ne measureReal_nonneg
    intro e
    change 0 = F μ t at e
    rw [← e, log_zero, mul_zero] at h'
    exact (not_lt_of_ge (neg_nonpos.mpr ha.le)) h'.2
  constructor
  · rw [← exp_log pos]; apply exp_le_exp.mpr; apply (div_le_iff₀ ht').mpr; linarith [h'.1]
  · conv_lhs => rw [← exp_log pos]
    apply exp_le_exp.mpr; apply (le_div_iff₀ ht').mpr; linarith [h'.2]

private lemma small_arg {a : ℝ} (ha : 0 < a) : Tendsto (fun z : ℝ => a / z) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.const_div_atTop a,
    (eventually_gt_atTop 0).mono fun _ hz => div_pos ha hz⟩

private lemma no_zero (hC : 0 < C) (h : Short μ C) : μ {0} = 0 := by
  let a := C / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have H := (small_arg ha).eventually (cdf_bounds h ha (show a < C by dsimp [a]; linarith)
    (show C < C + 1 by linarith))
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp; apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G := ℝ)))
  filter_upwards [H, eventually_gt_atTop (0 : ℝ)] with z hz hz0
  have H₀ : ({0} : Set ℝ≥0∞) ⊆ Iic (ENNReal.ofReal (a / z)) := by simp
  have E := (measureReal_mono (μ := μ) H₀).trans hz.2
  convert E using 2
  dsimp
  field_simp

-- A reciprocal exponential weight is integrable below C: its upper tail is bounded
-- by a power of exponent strictly below −1. Infinite passages have weight one.
private lemma inverse_exp_integrable (h : Short μ C) {a : ℝ} (ha : 0 < a) (hac : a < C) :
    Integrable (fun τ : ℝ≥0∞ => exp (a / τ.toReal)) μ := by
  let f (τ : ℝ≥0∞) := exp (a / τ.toReal)
  let b := (a + C) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hbc : b < C := by dsimp [b]; linarith
  have bound := ((small_arg ha).comp tendsto_log_atTop).eventually
    (cdf_bounds h (ha.trans hab) hbc (show C < C + 1 by linarith))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (bound.and (eventually_gt_atTop 1))
  have hK1 : 1 < K := (hK K le_rfl).2
  have tail (y : ℝ) (hy : K ≤ y) : μ {τ | y < f τ} ≤ ENNReal.ofReal (y ^ (-b / a)) := by
    have hy1 := (hK y hy).2
    have hl := log_pos hy1
    have hpos : 0 < y := by linarith
    have sub : {τ | y < f τ} ⊆ Iic (ENNReal.ofReal (a / log y)) := by
      intro τ ht
      have ht' : log y < a / τ.toReal := by rwa [← exp_lt_exp, exp_log hpos]
      have ht0 : 0 < τ.toReal := by
        apply lt_of_le_of_ne ENNReal.toReal_nonneg
        intro e; rw [← e, div_zero] at ht'; linarith
      rw [← ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp ht0).2.ne]
      apply ENNReal.ofReal_le_ofReal; apply (le_div_iff₀ hl).mpr
      linarith [(lt_div_iff₀ ht0).mp ht']
    apply (measure_mono sub).trans
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (rpow_nonneg hpos.le _)).mpr
    have E := (hK y hy).1.2
    change F μ (a / log y) ≤ exp (-b / (a / log y)) at E
    change F μ (a / log y) ≤ _
    rw [rpow_def_of_pos hpos]
    convert E using 2
    field_simp
  have meas : Measurable f := by dsimp [f]; fun_prop
  refine ⟨meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun τ => (exp_pos _).le)).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun τ => (exp_pos _).le) meas.aemeasurable]
  have hset : Ioi (0 : ℝ) ⊆ Ioc 0 K ∪ Ioi K := by intro x hx; by_cases h : x ≤ K <;> simp_all
  apply (lintegral_mono_set hset).trans_lt
  apply (lintegral_union_le _ _ _).trans_lt
  apply ENNReal.add_lt_top.mpr; constructor
  · apply (lintegral_mono (fun _ => prob_le_one)).trans_lt
    simp [Real.volume_Ioc]
  · have H := integrableOn_Ioi_rpow_of_lt (a := -b / a) (by rw [div_lt_iff₀ ha]; linarith)
      (show 0 < K by linarith)
    apply (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _
      fun y hy => tail y hy.le))).trans_lt
    exact H.lintegral_lt_top

-- For fixed shape the gamma density has no additional cost on the exponential scale.
private lemma gamma_lower (hβ : 0 < β) {η : ℝ} (hη : 0 < η) : ∃ k : ℝ, 0 < k ∧
    ∀ᶠ L : ℝ in atTop, ∀ r : ℝ, 0 < r → k * exp (-(1 + η) * L) ≤
      (gammaMeasure β r).real (Ioi (L / r)) := by
  let d := 1 + η
  have hd : 0 < d := by dsimp [d]; linarith
  refine ⟨1 / (d * Gamma β), by positivity [Gamma_pos_of_pos hβ], ?_⟩
  have small :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 - β) η hη).eventually_lt_const zero_lt_one
  obtain ⟨M, hM⟩ := eventually_atTop.mp small
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop (0 : ℝ)] with L hL hpos r hr
  rw [gammaMeasure_real_Ioi hβ hr (div_nonneg hpos.le hr.le),
    show r * (L / r) = L by field_simp, le_div_iff₀ (Gamma_pos_of_pos hβ)]
  have H := setIntegral_mono_on (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) L)
    (f := fun x => exp (-d * x)) (g := fun x => x ^ (β - 1) * exp (-x))
    (by simpa using ((integrableOn_rpow_mul_exp_neg_mul_Ioi hβ (s := 1) zero_lt_one).mono_set
      (Ioi_subset_Ioi hpos.le))) measurableSet_Ioi (fun x hx => by
      have xp : 0 < x := hpos.trans hx
      have e := hM x (hL.trans hx.le)
      rw [show 1 - β = -(β - 1) by ring, Real.rpow_neg xp.le, inv_mul_eq_div,
        div_lt_one (Real.rpow_pos_of_pos xp _)] at e
      rw [show -d * x = -η * x + (-x) by dsimp [d]; ring, exp_add]
      exact mul_le_mul_of_nonneg_right e.le (exp_pos _).le)
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hd)] at H
  change 1 / (d * Gamma β) * exp (-d * L) * Gamma β ≤ _
  unfold upperIncompleteGamma
  convert H using 1
  field_simp [(Gamma_pos_of_pos hβ).ne']

private lemma box_bound (hβ : 0 < β) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    F μ t * (gammaMeasure β r).real (Ioi t) ≤ (jointLaw μ β r).real beatEvent := by
  let := isProbabilityMeasure_gammaMeasure hβ hr
  rw [← measureReal_prod_prod]; apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  exact hz.1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mpr hz.2)

private lemma success_pos (hc : 0 < C) (hb : 0 < β) (h : Short μ C) {r : ℝ} (hr : 0 < r) :
    0 < (jointLaw μ β r).real beatEvent := by
  let := isProbabilityMeasure_gammaMeasure hb hr
  have bd := cdf_bounds h (a := C / 2) (by positivity) (by linarith) (show C < C + 1 by linarith)
  obtain ⟨t, ht, ht'⟩ := (bd.and self_mem_nhdsWithin).exists
  obtain ⟨k, hk, tail⟩ := gamma_lower hb (η := 1) zero_lt_one
  obtain ⟨L, hL, large⟩ := (tail.and (eventually_gt_atTop (r * t))).exists
  have hg : 0 < (gammaMeasure β r).real (Ioi t) :=
    ((mul_pos hk (exp_pos _)).trans_le (hL r hr)).trans_le (measureReal_mono
      (Ioi_subset_Ioi (le_div_iff₀ hr |>.mpr (by linarith))))
  exact (mul_pos ((exp_pos _).trans_le ht.1) hg).trans_le (box_bound hb hr (le_of_lt ht'))

-- Use the rectangle {τ ≤ C/L, σ > C/L} at rate L²/C. Each marginal costs about L.
private lemma success_lower (hc : 0 < C) (hb : 0 < β) (h : Short μ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ L : ℝ in atTop, k * exp (-(2 + 2 * δ) * L) ≤
      (jointLaw μ β (L ^ 2 / C)).real beatEvent := by
  obtain ⟨k, hk, tail⟩ := gamma_lower hb hδ
  refine ⟨k, hk, ?_⟩
  have cdf := (small_arg hc).eventually (cdf_bounds h (a := C / 2) (by positivity) (by linarith)
    (show C < C * (1 + δ) by nlinarith))
  filter_upwards [tail, cdf, eventually_gt_atTop (0 : ℝ)] with L ht hF hL
  let r := L ^ 2 / C
  have hr : 0 < r := by dsimp [r]; positivity
  have E := ht r hr
  have scale : L / r = C / L := by dsimp [r]; field_simp
  rw [scale] at E
  have H := mul_le_mul hF.1 E (mul_nonneg hk.le (exp_pos _).le) measureReal_nonneg
  apply le_trans _ (H.trans (box_bound hb hr (div_pos hc hL).le))
  rw [mul_left_comm, ← exp_add]; apply le_of_eq; congr 2; field_simp; ring

private lemma beat_meas : MeasurableSet beatEvent :=
  measurableSet_lt measurable_fst measurable_snd.ennreal_ofReal

private lemma beat_lt (z : Z) (hz : z ∈ beatEvent) : z.1.toReal < z.2 :=
  ENNReal.toReal_lt_of_lt_ofReal hz

private lemma conditional_integrability (hc : 0 < C) (hb : 0 < β) (h : Short μ C)
    {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (condLaw μ β r) ∧ ∀ m : ℝ, 1 ≤ m →
      Integrable (fun z : Z => z.1.toReal ^ m) (condLaw μ β r) := by
  let := isProbabilityMeasure_gammaMeasure hb hr
  let : IsProbabilityMeasure (jointLaw μ β r) := inferInstanceAs (IsProbabilityMeasure (μ.prod _))
  have pos := success_pos hc hb h hr
  have nz : jointLaw μ β r beatEvent ≠ 0 := (ENNReal.toReal_pos_iff.mp pos).1.ne'
  refine ⟨cond_isProbabilityMeasure nz, fun m hm => ?_⟩
  have hi : Integrable (fun y : ℝ => y ^ m) (gammaMeasure β r) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_rpow_gammaMeasure hb hr (by linarith)]
    exact (div_pos (Gamma_pos_of_pos (by linarith))
      (mul_pos (Gamma_pos_of_pos hb) (rpow_pos_of_pos hr _))).ne'
  apply Integrable.smul_measure (c := (jointLaw μ β r beatEvent)⁻¹) _ (ENNReal.inv_ne_top.mpr nz)
  apply (hi.comp_snd μ).restrict.mono'
    ((ENNReal.measurable_toReal.comp measurable_fst).pow_const m).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := jointLaw μ β r) beat_meas] with z hz
  change ‖z.1.toReal ^ m‖ ≤ z.2 ^ m
  simpa only [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg ENNReal.toReal_nonneg _)] using
    rpow_le_rpow ENNReal.toReal_nonneg (beat_lt z hz).le (by linarith : 0 ≤ m)

private lemma poly_bound {m : ℝ} (hm : 0 ≤ m) : ∃ B : ℝ, 0 < B ∧
    ∀ x : ℝ, 0 ≤ x → |x ^ m - 1| ≤ B * exp x := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m 1
    zero_lt_one).eventually_lt_const zero_lt_one)
  let B := (max T 1) ^ m + 2
  have b : 2 ≤ B := by dsimp [B]; linarith [rpow_nonneg (le_trans zero_le_one (le_max_right T 1)) m]
  refine ⟨B, by linarith, fun x hx => ?_⟩
  have ex : 1 ≤ exp x := Real.one_le_exp hx
  have H : |x ^ m - 1| ≤ x ^ m + 1 := by rw [abs_le]; constructor <;> linarith [rpow_nonneg hx m]
  apply H.trans
  by_cases e : T ≤ x
  · have h := hT x e
    rw [neg_one_mul, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr b) (exp_pos x).le]
  · have h := rpow_le_rpow hx ((le_of_not_ge e).trans (le_max_left T 1)) hm
    exact (show x ^ m + 1 ≤ B by dsimp [B]; linarith).trans
      (le_mul_of_one_le_right (by linarith) ex)

private lemma gap {d x : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hx : 0 < x) (far : d ≤ |x - 1|) :
    2 + d ^ 2 / 2 ≤ x + 1 / x := by
  have eq : (x + 1 / x - 2) * x = (x - 1) ^ 2 := by field_simp; ring
  by_cases e : x ≤ 2
  · have aux := sq_le_sq₀ hd.le (abs_nonneg _) |>.mpr far
    rw [sq_abs] at aux
    have small : d ^ 2 / 2 ≤ x + 1 / x - 2 := (mul_le_mul_iff_left₀ hx).mp (by
      nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr e)])
    linarith
  · have h : 1 / 2 ≤ x + 1 / x - 2 := (mul_le_mul_iff_left₀ hx).mp (by
      nlinarith [mul_nonneg (by linarith : 0 ≤ x - 2) (by linarith : 0 ≤ x - 1 / 2)])
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (by linarith : 0 ≤ 1 + d)]

private noncomputable def weight (a b r : ℝ) (z : Z) := exp (a / z.1.toReal) * exp (b * r * z.2)

private lemma weight_int (h : Short μ C) (hb : 0 < β) {a b r : ℝ}
    (ha : 0 < a) (hac : a < C) (hbr : b < 1) (hr : 0 < r) :
    Integrable (weight a b r) (jointLaw μ β r) ∧
    (∫ z, weight a b r z ∂jointLaw μ β r) =
      (∫ τ, exp (a / τ.toReal) ∂μ) * (1 / (1 - b)) ^ β := by
  have hlt : b * r < r := by nlinarith [mul_pos (sub_pos.mpr hbr) hr]
  refine ⟨(inverse_exp_integrable h ha hac).mul_prod
    (integrable_exp_mul_gammaMeasure hb hr hlt), ?_⟩
  let := isProbabilityMeasure_gammaMeasure hb hr
  unfold weight jointLaw
  rw [integral_prod_mul (fun τ : ℝ≥0∞ => exp (a / τ.toReal)) (fun y : ℝ => exp (b * r * y))]
  have H := mgf_gammaMeasure_of_lt hb hr hlt
  change (∫ y, exp (b * r * y) ∂gammaMeasure β r) = _ at H
  rw [H]; congr 2; field_simp

-- The only minimizer of x + 1 / x is x = 1. Off a fixed neighborhood the strict gap
-- absorbs both the polynomial moment and a small loss in each exponential weight.
private lemma off_bound {C m d ε B : ℝ} (hC : 0 < C) (hd : 0 < d) (hd1 : d ≤ 1)
    (near : ∀ x : ℝ, |x - 1| < d → |x ^ m - 1| ≤ ε) (hε : 0 ≤ ε) (hB : 0 < B)
    (poly : ∀ x : ℝ, 0 ≤ x → |x ^ m - 1| ≤ B * exp x) :
    let G := d ^ 2 / 2; let η := G / (4 * (2 + G))
    ∀ᶠ L : ℝ in atTop, ∀ z : Z, z ∈ beatEvent → 0 < z.1.toReal →
      |(z.1.toReal / (C / L)) ^ m - 1| ≤
        ε + B * exp (-(2 + G / 2) * L) * weight ((1 - η) * C) (1 - η) (L ^ 2 / C) z := by
  dsimp only
  let G := d ^ 2 / 2
  let η := G / (4 * (2 + G))
  have hG : 0 < G := by dsimp [G]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have cancel : η * (2 + G) = G / 4 := by dsimp [η]; field_simp
  have he : η < 1 / 2 := by dsimp [η]; rw [div_lt_iff₀ (by positivity)]; linarith
  filter_upwards [eventually_ge_atTop (1 / η), eventually_gt_atTop (0 : ℝ)] with L hL hL0 z hz hz0
  let x := z.1.toReal / (C / L)
  have hx : 0 < x := div_pos hz0 (div_pos hC hL0)
  change |x ^ m - 1| ≤ ε + B * exp (-(2 + G / 2) * L) * weight ((1 - η) * C) (1 - η) (L ^ 2 / C) z
  by_cases close : |x - 1| < d
  · exact (near x close).trans (le_add_of_nonneg_right (by unfold weight; positivity))
  · have ge := gap hd hd1 hx (le_of_not_gt close)
    change 2 + G ≤ x + 1 / x at ge
    apply (poly x hx.le).trans; apply le_trans _ (le_add_of_nonneg_left hε)
    unfold weight; rw [mul_assoc B, ← exp_add, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ hB.le; apply exp_le_exp.mpr
    have e₁ : C / z.1.toReal = L * (1 / x) := by dsimp [x]; field_simp
    have e₂ : (L ^ 2 / C) * z.1.toReal = L * x := by dsimp [x]; field_simp
    have e₃ : L * x ≤ (L ^ 2 / C) * z.2 := by rw [← e₂]; gcongr; exact (beat_lt z hz).le
    have e₄ : x ≤ η * L * x := by
      have := (div_le_iff₀ hη).mp hL; nlinarith [mul_le_mul_of_nonneg_right this hx.le]
    have coeff : 0 < 1 - 2 * η := by linarith
    have rate := mul_le_mul_of_nonneg_left ge (mul_pos coeff hL0).le
    have E : (1 - 2 * η) * (2 + G) = 2 + G / 2 := by linarith only [cancel]
    have pos : 0 ≤ η * L * (1 / x) := by positivity
    rw [show (1 - η) * C / z.1.toReal = (1 - η) * (L * (1 / x)) by rw [← e₁]; ring]
    have up := mul_le_mul_of_nonneg_left e₃ (show 0 ≤ 1 - η by linarith)
    nlinarith only [rate, up, pos, e₄, congrArg (fun a : ℝ => a * L) E]

-- Integrate the pointwise error under the actual conditional law. Its normalizing
-- factor is the reciprocal of the success probability, not an unspecified constant.
private lemma estimate {r m s A ε a b K : ℝ} (hc : 0 < C) (hb : 0 < β) (h : Short μ C)
    (hr : 0 < r) (hs : 0 < s) (hm : 1 ≤ m) (hA : 0 ≤ A)
    (point : ∀ z : Z, z ∈ beatEvent → 0 < z.1.toReal →
      |(z.1.toReal / s) ^ m - 1| ≤ ε + A * weight a b r z)
    (wi : Integrable (weight a b r) (jointLaw μ β r))
    (we : (∫ z, weight a b r z ∂jointLaw μ β r) = K) :
    |condMoment μ β r m / s ^ m - 1| ≤ ε + A * K / (jointLaw μ β r).real beatEvent := by
  let Q := jointLaw μ β r
  let P := condLaw μ β r
  let w := weight a b r
  have st := conditional_integrability hc hb h hr
  let : IsProbabilityMeasure P := st.1
  let : IsProbabilityMeasure (gammaMeasure β r) := isProbabilityMeasure_gammaMeasure hb hr
  have nz : Q beatEvent ≠ 0 := (ENNReal.toReal_pos_iff.mp (success_pos hc hb h hr)).1.ne'
  have hw : Integrable w P := wi.restrict.smul_measure (ENNReal.inv_ne_top.mpr nz)
  have wn (z : Z) : 0 ≤ w z := mul_nonneg (exp_pos _).le (exp_pos _).le
  have wu : (∫ z, w z ∂P) ≤ K / Q.real beatEvent := by
    change (∫ z, w z ∂((Q beatEvent)⁻¹ • Q.restrict beatEvent)) ≤ _
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul, ← we]
    exact mul_le_mul_of_nonneg_left
      (integral_mono_measure Measure.restrict_le_self (ae_of_all _ wn) wi) (by positivity)
  have ac : P ≪ Q.restrict beatEvent := Measure.smul_absolutelyContinuous
  have hn : ∀ᵐ τ ∂μ, τ ≠ 0 := by rw [ae_iff]; simpa using no_zero hc h
  have hq : ∀ᵐ z ∂Q, z.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae hn
  have hass : ∀ᵐ z ∂P, z ∈ beatEvent ∧ 0 < z.1.toReal := by
    apply ac.ae_le
    filter_upwards [ae_restrict_mem (μ := Q) beat_meas, ae_restrict_of_ae hq] with z hz hne
    exact ⟨hz, ENNReal.toReal_pos hne (ne_top_of_lt (lt_of_lt_of_le hz le_top))⟩
  let X (z : Z) := z.1.toReal ^ m / s ^ m
  have hi : Integrable X P := (st.2 m hm).div_const _
  have E : (∫ z, X z - 1 ∂P) = condMoment μ β r m / s ^ m - 1 := by
    rw [integral_sub hi (integrable_const 1), integral_const]; simp [X, integral_div, condMoment, P]
  rw [← E]; apply abs_integral_le_integral_abs.trans
  calc (∫ z, |X z - 1| ∂P) ≤ ∫ z, ε + A * w z ∂P := by
          apply integral_mono_ae (hi.sub (integrable_const 1)).abs
            ((integrable_const ε).add (hw.const_mul A))
          filter_upwards [hass] with z hz
          change |z.1.toReal ^ m / s ^ m - 1| ≤ ε + A * weight a b r z
          simpa only [Real.div_rpow ENNReal.toReal_nonneg hs.le] using point z hz.1 hz.2
    _ = ε + A * (∫ z, w z ∂P) := by
      rw [integral_add (integrable_const ε) (hw.const_mul A), integral_const_mul]
      simp
    _ ≤ _ := by rw [mul_div_assoc]; gcongr

-- Keep ε/2 for the near region. Outside it the extra exponential gap dominates
-- the loss in the lower bound on success.
private lemma scaled_limit (hc : 0 < C) (hb : 0 < β) (h : Short μ C) {m : ℝ} (hm : 1 ≤ m) :
    Tendsto (fun L : ℝ => condMoment μ β (L ^ 2 / C) m / (C / L) ^ m) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨D, hD, near⟩ := Metric.continuousAt_iff.mp ((Real.continuous_rpow_const hm0).continuousAt
    (x := (1 : ℝ))) (ε / 2) (by positivity)
  let d := min D 1
  have hd : 0 < d := lt_min hD zero_lt_one
  let G := d ^ 2 / 2
  let η := G / (4 * (2 + G))
  have hG : 0 < G := by dsimp [G]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have he : η < 1 := by dsimp [η]; rw [div_lt_one (by positivity)]; linarith
  let a := (1 - η) * C
  let b := 1 - η
  have ha : 0 < a := mul_pos (sub_pos.mpr he) hc
  have hac : a < C := by dsimp [a]; nlinarith [mul_pos hη hc]
  obtain ⟨B, hB, poly⟩ := poly_bound hm0
  have off := off_bound (m := m) hc hd (min_le_right D 1) (ε := ε / 2) (fun x hx => by
    have H := near (x := x) (hx.trans_le (min_le_left D 1)); simpa [Real.dist_eq] using H.le)
    (by positivity) hB poly
  obtain ⟨k, hk, den⟩ := success_lower hc hb h (δ := G / 8) (by positivity)
  let K := (∫ τ : ℝ≥0∞, exp (a / τ.toReal) ∂μ) * (1 / (1 - b)) ^ β
  have hK : 0 ≤ K := mul_nonneg (integral_nonneg fun _ => (exp_pos _).le)
    (rpow_nonneg (div_nonneg zero_le_one (by dsimp [b]; linarith)) _)
  have vanish : Tendsto (fun L : ℝ => B * K / k * exp (-(G / 4) * L)) atTop (𝓝 0) := by
    have E := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (G / 4) (by positivity)).const_mul
      (B * K / k)
    simpa using E
  filter_upwards [off, den, vanish.eventually_lt_const (by positivity : 0 < ε / 2),
    eventually_gt_atTop (0 : ℝ)] with L ho hden small hL
  have hr : 0 < L ^ 2 / C := by positivity
  have W := weight_int h hb ha hac (show b < 1 by dsimp [b]; linarith) hr
  have E := estimate hc hb h hr (div_pos hc hL) hm (mul_nonneg hB.le (exp_pos _).le) ho W.1 W.2
  rw [Real.dist_eq]; apply lt_of_le_of_lt E
  have num : 0 ≤ B * exp (-(2 + G / 2) * L) * K := by positivity
  have Q := div_le_div_of_nonneg_left num (mul_pos hk (exp_pos _)) hden
  have ratio : B * exp (-(2 + G / 2) * L) * K / (k * exp (-(2 + 2 * (G / 8)) * L)) =
      B * K / k * exp (-(G / 4) * L) := by
    rw [show -(G / 4) * L = -(2 + G / 2) * L - (-(2 + 2 * (G / 8)) * L) by ring, exp_sub]
    ring
  change k * exp (-(2 + 2 * (G / 8)) * L) ≤ _ at hden
  change B * K / k * exp (-(G / 4) * L) < ε / 2 at small
  change ε / 2 + B * exp (-(2 + G / 2) * L) * K / _ < ε
  linarith only [Q, ratio, small]

private lemma moment_limit (hc : 0 < C) (hb : 0 < β) (h : Short μ C) {m : ℝ} (hm : 1 ≤ m) :
    Tendsto (fun r : ℝ => condMoment μ β r m / (√(C / r)) ^ m) atTop (𝓝 1) := by
  have ht := tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop hc (tendsto_id (α := ℝ)))
  apply ((scaled_limit hc hb h hm).comp ht).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hs : 0 < √(C * r) := sqrt_pos.mpr (mul_pos hc hr)
  have hsq := sq_sqrt (mul_pos hc hr).le
  have scale : C / √(C * r) = √(C / r) := by
    apply (sq_eq_sq₀ (div_pos hc hs).le (sqrt_nonneg _)).mp
    rw [sq_sqrt (div_pos hc hr).le, div_pow, hsq]; field_simp
  change condMoment μ β ((√(C * r)) ^ 2 / C) m / (C/√(C * r)) ^ m = _
  rw [hsq, scale, mul_div_cancel_left₀ _ hc.ne']

-- Proof idea: in units of the scale `sqrt(C/r)`, the exponential cost of successful passage at
-- `x` is controlled by `x + 1/x`, whose unique minimum is at one. A strict gap off any
-- neighborhood of one absorbs all fixed polynomial moments, even if the unconditioned law has
-- mass at infinity. The proof uses only the short-time law, independence, and gamma tail
-- estimates.
/-- **Conditional moments under fast gamma inactivation.** Let `μ` be a passage-time
probability law satisfying `t log P(τ ≤ t) → -C` as `t → 0+`, where `C > 0`. For independent
inactivation of any fixed real shape `β > 0` and rate `λ > 0`, the success-conditioned law is
normalized and its moments of every real order `m ≥ 1` are integrable. These moments satisfy
`E[τ^m | τ < σ] ∼ (C / λ)^(m / 2)` as `λ → ∞`. Moreover, `λ Var[τ | τ < σ] → 0` and the
conditional coefficient of variation tends to zero.

Passage times take values in `ℝ≥0∞`, permitting failure to arrive. On `beatEvent` they are
finite, so `ENNReal.toReal` gives their actual value. No finite unconditional moment is
assumed. The short-time condition forces positive passage times almost surely. The leading
order is independent of the fixed shape: `β = 1` gives exponential inactivation, and positive
integer shapes give sums of independent exponential clocks with the same rate. This is an
asymptotic statement, without an assertion of equality at finite rates.

Sources: Sean D. Lawley, "The Effects of Fast Inactivation on Conditional First Passage Times
of Mortal Diffusive Searchers", SIAM Journal on Applied Mathematics 81 (2021), 1–24,
https://doi.org/10.1137/20m1324818; arXiv:2003.05515 (2020), Sections 2–3 (main theorem,
shape independence remark, and conditional variance and coefficient of variation corollary),
https://doi.org/10.48550/arXiv.2003.05515. -/
public theorem condMoments_gamma_inactivation
    (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] (C β : ℝ) (hC : 0 < C) (hβ : 0 < β)
    (hshort : Tendsto (fun t : ℝ => t * Real.log (μ (Iic (ENNReal.ofReal t))).toReal)
      (nhdsWithin 0 (Ioi 0)) (nhds (-C))) :
    (∀ r : ℝ, 0 < r → IsProbabilityMeasure (condLaw μ β r) ∧
      ∀ m : ℝ, 1 ≤ m → Integrable (fun z : ℝ≥0∞ × ℝ => Real.rpow z.1.toReal m)
        (condLaw μ β r)) ∧
    (∀ m : ℝ, 1 ≤ m →
      (fun r : ℝ => condMoment μ β r m) ~[atTop]
        (fun r : ℝ => Real.rpow (C / r) (m / 2))) ∧
    Tendsto (fun r : ℝ => r * condVariance μ β r) atTop (nhds 0) ∧
    Tendsto (fun r : ℝ => Real.sqrt (condVariance μ β r) / condMoment μ β r 1)
      atTop (nhds 0) := by
  have lim := fun m (hm : 1 ≤ m) => moment_limit hC hβ hshort hm
  have first := lim 1 le_rfl
  have second := lim 2 (by norm_num)
  simp only [rpow_one] at first
  simp only [rpow_two] at second
  have var : Tendsto (fun r => condVariance μ β r / (√(C / r)) ^ 2) atTop (𝓝 0) := by
    have H := second.sub (first.pow 2)
    simp only [one_pow, sub_self] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    obtain ⟨hp, hi⟩ := conditional_integrability hC hβ hshort hr
    let : IsProbabilityMeasure (condLaw μ β r) := hp
    have hm : AEStronglyMeasurable (fun z : Z => z.1.toReal) (condLaw μ β r) :=
      (ENNReal.measurable_toReal.comp measurable_fst).aestronglyMeasurable
    have hl : MemLp (fun z : Z => z.1.toReal) 2 (condLaw μ β r) :=
      (memLp_two_iff_integrable_sq hm).mpr
        (by change Integrable (fun z : Z => z.1.toReal ^ (2 : ℕ)) _
            simpa only [rpow_two] using hi 2 (by norm_num))
    rw [condVariance, variance_eq_sub hl, condMoment, condMoment]
    change (∫ z : Z, z.1.toReal ^ (2 : ℝ) ∂_) / _ - ((∫ z : Z, z.1.toReal ^ (1 : ℝ) ∂_) / _) ^ 2 = _
    simp only [rpow_one, rpow_two, Pi.pow_apply, div_pow, sub_div]
  refine ⟨fun _ hr => conditional_integrability hC hβ hshort hr, fun m hm => ?_, ?_, ?_⟩
  · apply (Asymptotics.isEquivalent_iff_tendsto_one _).mpr
    · apply (lim m hm).congr'; filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      change _ = condMoment μ β r m / (C / r) ^ (m / 2)
      rw [sqrt_eq_rpow, ← Real.rpow_mul (div_pos hC hr).le, show 1 / 2 * m = m / 2 by ring]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (rpow_pos_of_pos (div_pos hC hr) _).ne'
  · have H := var.const_mul C; rw [mul_zero] at H
    apply H.congr'; filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [sq_sqrt (div_pos hC hr).le]; field_simp
  · have H := var.sqrt.div first one_ne_zero
    simp only [sqrt_zero, zero_div] at H
    apply H.congr'; filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hs := sqrt_pos.mpr (div_pos hC hr)
    change √(condVariance μ β r / (√(C / r)) ^ 2) / (condMoment μ β r 1 / √(C / r)) = _
    rw [sqrt_div (show 0 ≤ condVariance μ β r from variance_nonneg _ _), sqrt_sq hs.le]; field_simp

end WantedExt.Biology.FastGammaInactivationMomentsWanted
