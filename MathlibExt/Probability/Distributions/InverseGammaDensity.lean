/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.InverseGamma
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Distributions.Gamma
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The inverse-gamma density and affine Fokker–Planck flux

Reciprocal substitution identifies the explicit density with `invGammaMeasure`. Differentiating
its product with `x²` gives the zero-current equation for multiplicative diffusion; the derivative
at zero is a genuine derivative of the zero extension.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology

namespace ProbabilityTheory

/-- For real shape `a` and scale `b`, the real inverse-gamma profile is
`b^a / Γ(a) * x^(-a-1) * exp(-b/x)` for `x > 0` and zero otherwise. It is a probability density
when both parameters are positive.

Sources: T. Lorenzi, H. Tettamanti and M. Zanella, arXiv:2511.15599, (41). -/
noncomputable def invGammaPDFReal (a b x : ℝ) : ℝ :=
  if 0 < x then b ^ a / Gamma a * x ^ (-a - 1) * exp (-b / x) else 0

/-- For positive shape `a` and scale `b`, integrating any measurable real-valued function `h`
against the inverse-gamma law is the same as integrating `invGammaPDFReal a b * h` on `(0,∞)`.
Both are Bochner integrals, zero for nonintegrable integrands.

Sources: T. Lorenzi, H. Tettamanti and M. Zanella, arXiv:2511.15599, (41); the integral identity
is derived here by the reciprocal change of variables. -/
theorem integral_invGammaMeasure_eq_integral_pdf {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ x, h x ∂invGammaMeasure a b = ∫ x in Ioi 0, invGammaPDFReal a b x * h x := by
  let g := fun y : ℝ => gammaPDFReal a b y * h y⁻¹
  calc
    _ = ∫ y, g y := by
      rw [invGammaMeasure, integral_map measurable_inv.aemeasurable hh.aestronglyMeasurable,
        integral_gammaMeasure_eq_integral_smul]
      simp only [g, toReal_gammaPDF ha hb, smul_eq_mul]
    _ = ∫ y in Ioi 0, g y := by
      rw [← integral_Ici_eq_integral_Ioi]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
      simp [g, gammaPDFReal, show ¬ 0 ≤ y from hy]
    _ = ∫ x in Ioi 0, (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • g (x ^ (-1 : ℝ)) :=
      (integral_comp_rpow_Ioi g (by norm_num : (-1 : ℝ) ≠ 0)).symm
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx' : 0 < x := hx
      simp only [g, rpow_neg_one, inv_inv, gammaPDFReal, ite_eq_left (inv_pos.mpr hx').le,
        invGammaPDFReal, ite_eq_left hx', abs_neg, abs_one, one_mul, smul_eq_mul,
        ← rpow_neg_eq_inv_rpow, div_eq_mul_inv, neg_mul]
      rw [show -a - 1 = ((-1 : ℝ) - 1) + -(a - 1) by ring, rpow_add hx']
      ring

/-- For `b > 0` and `a > 1`, the mean of the inverse-gamma law is `b / (a - 1)`.

Sources: T. Lorenzi, H. Tettamanti and M. Zanella, arXiv:2511.15599, §3.1 after (35). -/
theorem integral_id_invGammaMeasure {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    ∫ x, x ∂invGammaMeasure a b = b / (a - 1) := by
  have hmap : (∫ x, x ∂invGammaMeasure a b) = ∫ y, y⁻¹ ∂gammaMeasure a b :=
    integral_map (f := fun y : ℝ => y) measurable_inv.aemeasurable
      (show Measurable (fun y : ℝ => y) from measurable_id).aestronglyMeasurable
  have hm := integral_rpow_gammaMeasure (zero_lt_one.trans ha) hb (by linarith : -a < -1)
  rw [hmap]
  simp only [rpow_neg_one, ← sub_eq_add_neg] at hm
  rw [hm]
  have hΓ : Gamma a = (a - 1) * Gamma (a - 1) := by
    simpa using Gamma_add_one (sub_pos.mpr ha).ne'
  rw [hΓ]
  field_simp [(Gamma_pos_of_pos (sub_pos.mpr ha)).ne', hb.ne', (sub_pos.mpr ha).ne']

private theorem weighted_eq {a b x : ℝ} (hx : 0 < x) :
    x ^ 2 * invGammaPDFReal a b x = b ^ a / Gamma a * x ^ (1 - a) * exp (-b / x) := by
  rw [invGammaPDFReal, ite_eq_left hx, show 1 - a = (-a - 1) + (2 : ℝ) by ring, rpow_add hx,
    rpow_two]
  ring

/-- For real shape `a`, positive scale `b` and `x ≥ 0`, the derivative of `y² f(y)` at `x` is
`(b + (1 - a) x) f(x)`, where `f` is the zero-extended inverse-gamma profile. In particular the
weighted profile has derivative zero at the boundary, not just a zero limiting current.

Sources: T. Lorenzi, H. Tettamanti and M. Zanella, arXiv:2511.15599, (31)–(35); the boundary
derivative for the zero extension is derived here. -/
theorem hasDerivAt_sq_mul_invGammaPDFReal {a b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    HasDerivAt (fun y => y ^ 2 * invGammaPDFReal a b y)
      ((b + (1 - a) * x) * invGammaPDFReal a b x) x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [invGammaPDFReal, lt_irrefl, ite_false, mul_zero]
    apply hasDerivAt_iff_tendsto_slope_left_right.mpr
    constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
      simp [slope, hy.not_gt]
    · have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a b hb).comp
          tendsto_inv_nhdsGT_zero
      have h' := h.const_mul (b ^ a / Gamma a)
      rw [mul_zero] at h'
      apply h'.congr'
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      simp only [Function.comp_apply, slope, vsub_eq_sub, sub_zero, smul_eq_mul, ite_eq_left hy,
        lt_irrefl, ite_false, mul_zero, ← rpow_neg_eq_inv_rpow, rpow_sub_one hy.ne',
        div_eq_mul_inv, neg_mul]
      field_simp [hy.ne']
  · have hd := (((Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl hx.ne')).const_mul
        (b ^ a / Gamma a)).mul (((hasDerivAt_const x (-b)).fun_div (hasDerivAt_id x) hx.ne').exp))
    have he : (fun y => y ^ 2 * invGammaPDFReal a b y) =ᶠ[𝓝 x]
        (fun y => b ^ a / Gamma a * y ^ (1 - a) * exp (-b / y)) := by
      filter_upwards [lt_mem_nhds hx] with y hy using weighted_eq hy
    convert hd.congr_of_eventuallyEq he using 1
    simp only [id_eq, zero_mul, mul_one, zero_sub, neg_neg,
      invGammaPDFReal, ite_eq_left hx, rpow_sub_one hx.ne' (1 - a)]
    rw [show 1 - a = (-a - 1) + (2 : ℝ) by ring, rpow_add hx, rpow_two]
    field_simp [hx.ne']
    ring

/-- On the positive half-line `f` is a stationary probability density with mean `m` for affine
current `(k x - c) f + d (x² f)'` if it is everywhere nonnegative, has mass one, `x f(x)` is
integrable on `(0,∞)` with integral `m`, and `x² f` has a derivative making the current zero at
every `x ≥ 0`. The derivative at zero is taken for the supplied real-line extension of `f`.

Sources: T. Lorenzi, H. Tettamanti and M. Zanella, arXiv:2511.15599, (1), (2), (24), (26), (31). -/
def IsAffineNoFluxEquilibrium (f : ℝ → ℝ) (m k c d : ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∫ x in Ioi 0, f x) = 1 ∧ (∫ x in Ioi 0, x * f x) = m ∧
    IntegrableOn (fun x => x * f x) (Ioi 0) ∧
    ∀ x, 0 ≤ x → ∃ D, HasDerivAt (fun y => y ^ 2 * f y) D x ∧ (k * x - c) * f x + d * D = 0

/-- For `a > 1`, `b > 0`, and any real multiplier `d`, the inverse-gamma density of shape `a`
and scale `b` has mean `b/(a-1)` and zero current on `[0,∞)` for `k = d(a-1)` and `c = db`.

Sources: T. Lorenzi, H. Tettamanti and M. Zanella, arXiv:2511.15599, (31)–(35), in affine form. -/
theorem isAffineNoFluxEquilibrium_invGammaPDFReal {a b : ℝ} (ha : 1 < a) (hb : 0 < b) (d : ℝ) :
    IsAffineNoFluxEquilibrium (invGammaPDFReal a b) (b / (a - 1)) (d * (a - 1)) (d * b) d := by
  have ha' := zero_lt_one.trans ha
  have := isProbabilityMeasure_invGammaMeasure ha' hb
  have hm : (∫ x in Ioi 0, x * invGammaPDFReal a b x) = b / (a - 1) := by
    simpa only [id_eq, mul_comm] using ((integral_invGammaMeasure_eq_integral_pdf ha' hb
      (h := fun x => x) measurable_id).symm.trans (integral_id_invGammaMeasure ha hb))
  have hint := Integrable.of_integral_ne_zero (hm.trans_ne (div_pos hb (sub_pos.mpr ha)).ne')
  refine ⟨fun x => ?_, ?_, hm, hint, fun x hx => ?_⟩
  · unfold invGammaPDFReal
    split_ifs <;> positivity
  · simpa using (integral_invGammaMeasure_eq_integral_pdf ha' hb
      (h := fun _ => 1) measurable_const).symm
  · exact ⟨_, hasDerivAt_sq_mul_invGammaPDFReal hb hx, by ring⟩

/-- If `f` and `g` are stationary unit-mass profiles with the same affine current coefficients
`k,c,d` and respective means `m,n`, `d ≠ 0`, and `g` is strictly positive on `(0,∞)`, then the
profiles agree on `(0,∞)`. No value at a single boundary point is inferred from the unit mass.

Sources: T. Lorenzi, H. Tettamanti and M. Zanella, arXiv:2511.15599, §3.1, (31)–(35); the
uniqueness argument for general affine currents is derived here. -/
theorem IsAffineNoFluxEquilibrium.eqOn {f g : ℝ → ℝ} {m n k c d : ℝ}
    (hf : IsAffineNoFluxEquilibrium f m k c d) (hg : IsAffineNoFluxEquilibrium g n k c d)
    (hd : d ≠ 0) (hpos : ∀ x, 0 < x → 0 < g x) : EqOn f g (Ioi 0) := by
  let F := fun x : ℝ => x ^ 2 * f x
  let G := fun x : ℝ => x ^ 2 * g x
  have hratio (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y => F y / G y) 0 x := by
    obtain ⟨u, hu, hflux⟩ := hf.2.2.2.2 x hx.le
    obtain ⟨v, hv, hflux'⟩ := hg.2.2.2.2 x hx.le
    have hcross : d * (u * g x - f x * v) = 0 := by
      linear_combination g x * hflux - f x * hflux'
    have hz := (mul_eq_zero.mp hcross).resolve_left hd
    have hG : G x ≠ 0 := mul_ne_zero (pow_ne_zero _ hx.ne') (hpos x hx).ne'
    have hu' : HasDerivAt F u x := hu
    have hv' : HasDerivAt G v x := hv
    convert hu'.fun_div hv' hG using 1
    dsimp [F, G]
    rw [show u * (x ^ 2 * g x) - x ^ 2 * f x * v = x ^ 2 * (u * g x - f x * v) by ring, hz]
    simp
  obtain ⟨K, hK⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (hratio x hx).differentiableAt.differentiableWithinAt) (fun x hx =>
      (hratio x hx).deriv)
  have hfg : EqOn f (fun x => K * g x) (Ioi 0) := by
    intro x hx
    have hxn : x ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hx)
    have he := (div_eq_iff (mul_ne_zero hxn (hpos x hx).ne')).mp (hK x hx)
    apply mul_left_cancel₀ hxn
    simpa [F, G, mul_left_comm, mul_assoc, mul_comm] using he
  have hone : K = 1 := by
    have h := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hfg
    rw [hf.2.1, integral_const_mul, hg.2.1, mul_one] at h
    exact h.symm
  simpa [hone] using hfg

end ProbabilityTheory
