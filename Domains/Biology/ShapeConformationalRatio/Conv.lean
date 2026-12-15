/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Fisher

/-! # Convolution with the exponential density

For a bounded kernel `k`, `cv0 lam k W = ∫ s, w s * k (W - s)` and
`cv1 lam k W = ∫ s, w s * (s * k (W - s))`, with `w` the exponential density.  They satisfy a
semigroup recursion and, for `C¹` kernels, differential identities.
-/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Conv

open Domains.Biology.ShapeConformationalRatio.GevCore

/- Convolution of the exponential density with `k`. -/
def cv0 (lam : ℝ) (k : ℝ → ℝ) (W : ℝ) : ℝ := ∫ s, exponentialPDFReal lam s * k (W - s)

/- First-moment convolution. -/
def cv1 (lam : ℝ) (k : ℝ → ℝ) (W : ℝ) : ℝ := ∫ s, exponentialPDFReal lam s * (s * k (W - s))

variable {lam : ℝ} {k k' : ℝ → ℝ} {C C' : ℝ}

theorem integrable_cv0 (hlam : 0 < lam) (hk : Measurable k) (hC : ∀ x, |k x| ≤ C) (W : ℝ) :
    Integrable (fun s => exponentialPDFReal lam s * k (W - s)) := by
  refine Integrable.mono' ((integrable_exponentialPDFReal hlam).mul_const C)
    ((measurable_exponentialPDFReal lam).mul (hk.comp (measurable_const.sub measurable_id))
      ).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exponentialPDFReal_nonneg' hlam.le s)]
  exact mul_le_mul_of_nonneg_left (hC _) (exponentialPDFReal_nonneg' hlam.le s)

theorem integrable_cv1 (hlam : 0 < lam) (hk : Measurable k) (hC : ∀ x, |k x| ≤ C) (W : ℝ) :
    Integrable (fun s => exponentialPDFReal lam s * (s * k (W - s))) := by
  refine Integrable.mono' ((integrable_mul_exponentialPDFReal hlam).norm.mul_const C)
    ((measurable_exponentialPDFReal lam).mul (measurable_id.mul
      (hk.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  have hw := exponentialPDFReal_nonneg' hlam.le s
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_mul]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  nlinarith [abs_nonneg s, abs_nonneg (k (W - s)), hC (W - s), mul_nonneg hw (abs_nonneg s),
    mul_le_mul_of_nonneg_left (hC (W - s)) (mul_nonneg hw (abs_nonneg s))]


theorem measurable_of_hasDerivAt (hk : ∀ x, HasDerivAt k (k' x) x) : Measurable k :=
  (continuous_iff_continuousAt.2 fun x => (hk x).continuousAt).measurable

theorem measurable_deriv_of_hasDerivAt (hk : ∀ x, HasDerivAt k (k' x) x) : Measurable k' := by
  have : k' = deriv k := funext fun x => (hk x).deriv.symm
  rw [this]; exact measurable_deriv k

theorem hasDerivAt_cv0 (hlam : 0 < lam) (hk : ∀ x, HasDerivAt k (k' x) x)
    (hC : ∀ x, |k x| ≤ C) (hC' : ∀ x, |k' x| ≤ C') (W : ℝ) :
    HasDerivAt (cv0 lam k) (cv0 lam k' W) W := by
  have hkm := measurable_of_hasDerivAt hk
  have hk'm := measurable_deriv_of_hasDerivAt hk
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun W s => exponentialPDFReal lam s * k (W - s))
    (F' := fun W s => exponentialPDFReal lam s * k' (W - s))
    (bound := fun s => exponentialPDFReal lam s * C') (x₀ := W) (s := Set.univ)
    Filter.univ_mem
    (Eventually.of_forall fun W' =>
      ((measurable_exponentialPDFReal lam).mul
        (hkm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
    (integrable_cv0 hlam hkm hC W)
    ((measurable_exponentialPDFReal lam).mul
      (hk'm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    (Eventually.of_forall fun s W' _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exponentialPDFReal_nonneg' hlam.le s)]
      exact mul_le_mul_of_nonneg_left (hC' _) (exponentialPDFReal_nonneg' hlam.le s))
    ((integrable_exponentialPDFReal hlam).mul_const C')
    (Eventually.of_forall fun s W' _ =>
      ((hk (W' - s)).comp_sub_const W' s).const_mul (exponentialPDFReal lam s))).2
  exact this

theorem hasDerivAt_cv1 (hlam : 0 < lam) (hk : ∀ x, HasDerivAt k (k' x) x)
    (hC : ∀ x, |k x| ≤ C) (hC' : ∀ x, |k' x| ≤ C') (W : ℝ) :
    HasDerivAt (cv1 lam k) (cv1 lam k' W) W := by
  have hkm := measurable_of_hasDerivAt hk
  have hk'm := measurable_deriv_of_hasDerivAt hk
  have hmul : ∀ s : ℝ, 0 ≤ exponentialPDFReal lam s := exponentialPDFReal_nonneg' hlam.le
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun W s => exponentialPDFReal lam s * (s * k (W - s)))
    (F' := fun W s => exponentialPDFReal lam s * (s * k' (W - s)))
    (bound := fun s => |s| * exponentialPDFReal lam s * C') (x₀ := W) (s := Set.univ)
    Filter.univ_mem
    (Eventually.of_forall fun W' =>
      ((measurable_exponentialPDFReal lam).mul (measurable_id.mul
        (hkm.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable)
    (integrable_cv1 hlam hkm hC W)
    ((measurable_exponentialPDFReal lam).mul (measurable_id.mul
      (hk'm.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
    (Eventually.of_forall fun s W' _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hmul s), abs_mul]
      have := mul_le_mul_of_nonneg_left (hC' (W' - s)) (mul_nonneg (hmul s) (abs_nonneg s))
      nlinarith)
    ((integrable_mul_exponentialPDFReal hlam).abs.mul_const C' |>.congr
      (Eventually.of_forall fun s => by simp only [abs_mul, abs_of_nonneg (hmul s)]))
    (Eventually.of_forall fun s W' _ =>
      (((hk (W' - s)).comp_sub_const W' s).const_mul s).const_mul (exponentialPDFReal lam s))).2
  exact this


theorem integral_w_mul (lam : ℝ) (h : ℝ → ℝ) :
    ∫ s, exponentialPDFReal lam s * h s =
      ∫ s in Set.Ioi 0, lam * Real.exp (-(lam * s)) * h s := by
  have e : (fun s => exponentialPDFReal lam s * h s) =
      Set.indicator (Set.Ici 0) (fun s => lam * Real.exp (-(lam * s)) * h s) := by
    funext s
    rw [exponentialPDFReal_eq]
    by_cases hs : 0 ≤ s <;> simp [Set.indicator, hs]
  rw [e, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

theorem integrableOn_w_mul {lam : ℝ} {h : ℝ → ℝ}
    (hh : Integrable (fun s => exponentialPDFReal lam s * h s)) :
    IntegrableOn (fun s => lam * Real.exp (-(lam * s)) * h s) (Set.Ioi 0) := by
  refine hh.integrableOn.congr_fun (fun s hs => ?_) measurableSet_Ioi
  beta_reduce
  rw [exponentialPDFReal_eq, ite_eq_left (le_of_lt hs)]

theorem cv0_deriv_eq (hlam : 0 < lam) (hk : ∀ x, HasDerivAt k (k' x) x)
    (hC : ∀ x, |k x| ≤ C) (hC' : ∀ x, |k' x| ≤ C') (W : ℝ) :
    cv0 lam k' W = lam * k W - lam * cv0 lam k W := by
  have hkm := measurable_of_hasDerivAt hk
  have hk'm := measurable_deriv_of_hasDerivAt hk
  unfold cv0
  rw [integral_w_mul, integral_w_mul]
  have hI0 := integrableOn_w_mul (integrable_cv0 hlam hkm hC W)
  have hI1 := integrableOn_w_mul (integrable_cv0 hlam hk'm hC' W)
  set u : ℝ → ℝ := fun s => lam * Real.exp (-(lam * s)) with hu
  set u' : ℝ → ℝ := fun s => -(lam * lam * Real.exp (-(lam * s))) with hu'
  set v : ℝ → ℝ := fun s => -k (W - s) with hv
  set v' : ℝ → ℝ := fun s => k' (W - s) with hv'
  have hud : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' s) s := fun s _ => by
    have := ((hasDerivAt_id s).const_mul lam).neg.exp.const_mul lam
    simp only [hu, hu']
    convert this using 1 <;> simp; ring
  have hvd : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' s) s := fun s _ => by
    have h3 := ((hk (W - s)).comp_const_sub W s).neg
    exact h3.congr_deriv (by simp [hv'])
  have hcont : Continuous (fun s => u s * v s) := by
    have hkc : Continuous k := continuous_iff_continuousAt.2 fun x => (hk x).continuousAt
    simp only [hu, hv]
    fun_prop
  have hzero : Tendsto (fun s => u s * v s) (𝓝[>] 0) (𝓝 (lam * (-k W))) := by
    have := hcont.tendsto 0
    simp only [hu, hv] at this ⊢
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  have hinf : Tendsto (fun s => u s * v s) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun s => lam * Real.exp (-(lam * s)) * C) (fun s => ?_) ?_
    · simp only [hu, hv, Real.norm_eq_abs, abs_mul, abs_neg]
      rw [abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
    · have : Tendsto (fun s : ℝ => Real.exp (-(lam * s))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop hlam))
      simpa using (this.const_mul lam).mul_const C
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (u := u) (v := v) (u' := u') (v' := v')
    hud hvd (by exact hI1)
    (by
      simp only [Pi.mul_def, hu', hv]
      refine IntegrableOn.congr_fun (hI0.const_mul lam) (fun s _ => ?_) measurableSet_Ioi
      ring)
    hzero hinf
  simp only [hu, hv'] at key
  have e2 : ∫ s in Set.Ioi (0:ℝ), u' s * v s =
      lam * ∫ s in Set.Ioi (0:ℝ), lam * Real.exp (-(lam * s)) * k (W - s) := by
    rw [← integral_const_mul]; congr 1; funext s; simp only [hu', hv]; ring
  rw [e2] at key
  have e3 : ∫ s in Set.Ioi (0:ℝ), lam * Real.exp (-(lam * s)) * k' (W - s) = lam * k W - lam * ∫ s
      in Set.Ioi (0:ℝ), lam * Real.exp (-(lam * s)) * k (W - s) := by
    linarith
  exact e3


theorem cv1_deriv_eq (hlam : 0 < lam) (hk : ∀ x, HasDerivAt k (k' x) x)
    (hC : ∀ x, |k x| ≤ C) (hC' : ∀ x, |k' x| ≤ C') (W : ℝ) :
    cv1 lam k' W = cv0 lam k W - lam * cv1 lam k W := by
  have hkm := measurable_of_hasDerivAt hk
  have hk'm := measurable_deriv_of_hasDerivAt hk
  unfold cv1 cv0
  rw [integral_w_mul, integral_w_mul, integral_w_mul]
  have hI0 := integrableOn_w_mul (integrable_cv0 hlam hkm hC W)
  have hI1 := integrableOn_w_mul (integrable_cv1 hlam hkm hC W)
  have hI1' := integrableOn_w_mul (integrable_cv1 hlam hk'm hC' W)
  set u : ℝ → ℝ := fun s => lam * s * Real.exp (-(lam * s)) with hu
  set u' : ℝ → ℝ := fun s => lam * Real.exp (-(lam * s)) * (1 - lam * s) with hu'
  set v : ℝ → ℝ := fun s => -k (W - s) with hv
  set v' : ℝ → ℝ := fun s => k' (W - s) with hv'
  have hud : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' s) s := fun s _ => by
    have h1 := ((hasDerivAt_id s).const_mul lam)
    have h2 := ((hasDerivAt_id s).const_mul lam).neg.exp
    have := (h1.mul h2)
    simp only [hu, hu']
    convert this using 1
    · funext x; simp
    · simp; ring
  have hvd : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' s) s := fun s _ => by
    have h3 := ((hk (W - s)).comp_const_sub W s).neg
    exact h3.congr_deriv (by simp [hv'])
  have hcont : Continuous (fun s => u s * v s) := by
    have hkc : Continuous k := continuous_iff_continuousAt.2 fun x => (hk x).continuousAt
    simp only [hu, hv]
    fun_prop
  have hzero : Tendsto (fun s => u s * v s) (𝓝[>] 0) (𝓝 0) := by
    have := hcont.tendsto 0
    simp only [hu, hv] at this ⊢
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  have hinf : Tendsto (fun s => u s * v s) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-lam * x)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 lam hlam
    refine squeeze_zero_norm' (a := fun s => lam * C * (s ^ (1 : ℝ) * Real.exp (-lam * s)))
      ?_ (by simpa using h0.const_mul (lam * C))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simp only [hu, hv, Real.norm_eq_abs, abs_mul, abs_neg, Real.rpow_one]
    rw [abs_of_pos hlam, abs_of_nonneg hs, abs_of_pos (Real.exp_pos _), neg_mul]
    have := mul_le_mul_of_nonneg_left (hC (W - s)) (by positivity : 0 ≤ lam * s * Real.exp (-(lam *
        s)))
    nlinarith [this]
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (u := u) (v := v) (u' := u') (v' := v')
    hud hvd
    (by
      refine IntegrableOn.congr_fun hI1' (fun s _ => ?_) measurableSet_Ioi
      simp only [Pi.mul_apply, hu, hv']; ring)
    (by
      refine IntegrableOn.congr_fun ((hI0.const_mul (-1)).add (hI1.const_mul lam))
        (fun s _ => ?_) measurableSet_Ioi
      simp only [Pi.mul_apply, Pi.add_apply, hu', hv]; ring)
    hzero hinf
  have e1 : ∫ s in Set.Ioi (0:ℝ), u s * v' s =
      ∫ s in Set.Ioi (0:ℝ), lam * Real.exp (-(lam * s)) * (s * k' (W - s)) := by
    congr 1; funext s; simp only [hu, hv']; ring
  have e2 : ∫ s in Set.Ioi (0:ℝ), u' s * v s =
      -(∫ s in Set.Ioi (0:ℝ), lam * Real.exp (-(lam * s)) * k (W - s)) +
        lam * ∫ s in Set.Ioi (0:ℝ), lam * Real.exp (-(lam * s)) * (s * k (W - s)) := by
    have h2 : IntegrableOn (fun s => lam * Real.exp (-(lam * s)) * (s * k (W - s))) (Set.Ioi 0) :=
        hI1
    have h0n : IntegrableOn (fun s => -(lam * Real.exp (-(lam * s)) * k (W - s))) (Set.Ioi 0) :=
      hI0.neg
    have h3 : IntegrableOn (fun s => lam * (lam * Real.exp (-(lam * s)) * (s * k (W - s))))
        (Set.Ioi 0) := h2.const_mul lam
    rw [← integral_const_mul, ← integral_neg, ← integral_add h0n h3]
    congr 1; funext s; simp only [hu', hv]; ring
  rw [e1, e2] at key
  linarith

end Domains.Biology.ShapeConformationalRatio.Conv
