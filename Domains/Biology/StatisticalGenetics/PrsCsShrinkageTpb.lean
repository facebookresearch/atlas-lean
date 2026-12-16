/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.PolygenicRiskScore
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.Distributions.GaussianConditioning
import MathlibExt.Probability.Distributions.GammaLIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Posterior mean and local shrinkage in PRS-CS

When the columns of `Z` are standardized to have squared norm `N`, as in Ge et al., the score
`Zᵀy / N` gives the marginal least-squares estimates: each coefficient comes from regressing `y`
on one column. The posterior-mean identity holds for arbitrary `Z`, even when it is rank deficient.
For an identity LD matrix, each posterior mean depends only on its own score.

`tpbMeasure a b φ` is defined for arbitrary real parameters. When `a, b, φ > 0`, it is the
probability law of the shrinkage factor, obtained by integrating out the gamma rate and applying
the shrinkage map to the local scale.

## References

* [T. Ge et al., *Polygenic prediction via Bayesian regression and continuous shrinkage
  priors*][ge2019prsCS]
* [A. Armagan, D. B. Dunson and M. Clyde, *Generalized beta mixtures of Gaussians*
  (Proposition 1)][armagan2011generalizedBeta]
-/

namespace WantedExt.Biology.StatisticalGenetics.PrsCsShrinkageTpbWanted

open MeasureTheory ProbabilityTheory Matrix

@[expose] public section

/-- The prior scale matrix `T = diag(φψ₁, …, φψ_M)` of the local scales `ψ`. -/
noncomputable def priorScale {M : ℕ} (φ : ℝ) (ψ : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun j => φ * ψ j)

/-- The marginal least-squares estimates `β̂ = Zᵀy / N` for the phenotype `y`. -/
noncomputable def marginalEstimates {N M : ℕ} (Z : Matrix (Fin N) (Fin M) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin M) :=
  (N : ℝ)⁻¹ • toEuclideanLin Zᵀ y

/-- The local shrinkage factor `τ = 1 / (1 + φ ψ)` of one marker: with unlinked
markers (`D = I`) the posterior mean is `E[β_j | β̂_j] = (1 - τ_j) β̂_j`.
For `φ, ψ > 0` it lies in `(0, 1)`. -/
noncomputable def shrinkageFactor (φ : ℝ) (ψ : ℝ) : ℝ := 1 / (1 + φ * ψ)

/-- The three-parameter beta density `f(x; a, b, φ) = Γ(a+b) / (Γ(a) Γ(b)) ·
φ^b · x^(b-1) (1-x)^(a-1) (1 + (φ-1)x)^(-(a+b))` for `0 < x < 1`, and `0`
otherwise. For `φ = 1` this is the `Beta(b, a)` density. -/
noncomputable def tpbDensityReal (a b φ x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then
    (Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b)) * φ ^ b * x ^ (b - 1) *
      (1 - x) ^ (a - 1) * (1 + (φ - 1) * x) ^ (-(a + b))
  else
    0

/-- The three-parameter beta law on `ℝ`: Lebesgue measure with density
`tpbDensityReal a b φ`, supported on `(0, 1)`. -/
noncomputable def tpbMeasure (a b φ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (tpbDensityReal a b φ x))

end

open MetaMathlibExt
open MathlibExt.Biology.StatisticalGenetics.PolygenicRiskScore
open scoped ENNReal

private lemma shrinkage_mem {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ) :
    0 < shrinkageFactor φ ψ ∧ shrinkageFactor φ ψ < 1 := by
  unfold shrinkageFactor
  have h := mul_pos hφ hψ
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

private lemma unit_scale_beta (a b : ℝ) : tpbMeasure a b 1 = betaMeasure b a := by
  unfold tpbMeasure betaMeasure
  congr 1
  funext x
  by_cases hx : 0 < x ∧ x < 1
  · simp only [tpbDensityReal, betaPDF, betaPDFReal, hx, Real.one_rpow, mul_one,
      sub_self, zero_mul, add_zero, beta, one_div, inv_div, add_comm b a,
      mul_comm (Real.Gamma b) (Real.Gamma a)]
  · simp [tpbDensityReal, betaPDF, betaPDFReal, hx]

-- If the conditional mean already factors through a statistic, keep only that statistic.
private lemma condition_statistic {Ω Y S E : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → E} {y : Ω → Y} {s : Y → S} {g : S → E}
    (hy : Measurable y) (hs : Measurable s) (hg : Measurable g)
    (h : condExp (.comap y inferInstance) μ X =ᵐ[μ] fun ω => g (s (y ω))) :
    condExp (.comap (fun ω => s (y ω)) inferInstance) μ X =ᵐ[μ] fun ω => g (s (y ω)) := by
  have hle := (hs.comp (comap_measurable y)).comap_le
  have hmeas := hg.comp (comap_measurable (fun ω => s (y ω)))
  exact (condExp_condExp_of_le hle hy.comap_le).symm.trans <| (condExp_congr_ae h).trans <|
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (hs.comp hy).comap_le
      hmeas.stronglyMeasurable (integrable_condExp.congr h))

private lemma inv_scale {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} (hA : A.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  let _ := invertibleOfNonzero hc.ne'
  rw [Matrix.inv_smul A c ((isUnit_iff_isUnit_det _).mp hA.isUnit), invOf_eq_inv]

private lemma gram_ld {N M : ℕ} (Z : Matrix (Fin N) (Fin M) ℝ) :
    ldMatrix Z = (N : ℝ)⁻¹ • (Zᵀ * Z) := by
  ext j k
  simp [MathlibExt.Biology.StatisticalGenetics.LDScore.ldCorr, Matrix.mul_apply, div_eq_inv_mul]

-- Work with the precision of the posterior given the full phenotype first. Its factorization
-- through the marginal estimates then gives the same mean on their smaller σ-algebra.
private lemma score_mean {N M : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Z : Matrix (Fin N) (Fin M) ℝ)
    {β : Ω → EuclideanSpace ℝ (Fin M)} {ε : Ω → EuclideanSpace ℝ (Fin N)}
    (hβ : Measurable β) (hε : Measurable ε) (hind : IndepFun β ε μ)
    {σ2 : ℝ} (hσ : 0 < σ2) {T : Matrix (Fin M) (Fin M) ℝ} (hT : T.PosDef)
    (hβl : μ.map β = multivariateGaussian 0 ((σ2 / (N : ℝ)) • T))
    (hεl : μ.map ε = multivariateGaussian 0 (σ2 • (1 : Matrix (Fin N) (Fin N) ℝ))) :
    let y := fun ω => toEuclideanLin Z (β ω) + ε ω
    condExp (.comap (fun ω => marginalEstimates Z (y ω)) inferInstance) μ β =ᵐ[μ]
      fun ω => toEuclideanLin (ldMatrix Z + T⁻¹)⁻¹ (marginalEstimates Z (y ω)) := by
  intro y
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let c := (N : ℝ) / σ2
  have hc : 0 < c := div_pos hn hσ
  let A := ldMatrix Z + T⁻¹
  have hGram : (Zᵀ * Z).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Z
  have hA : A.PosDef := PosDef.posSemidef_add (gram_ld Z ▸ hGram.smul (inv_pos.mpr hn).le) hT.inv
  have hΛ := hT.inv.smul hc
  have hprior : μ.map β = multivariateGaussian 0 (c • T⁻¹)⁻¹ := by
    rw [inv_scale hT.inv hc, Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
      hT.isUnit), show c⁻¹ = σ2 / N from inv_div .., hβl]
  have hprec : c • T⁻¹ + σ2⁻¹ • (Zᵀ * Z) = c • A := by
    have hcN : c * (N : ℝ)⁻¹ = σ2⁻¹ := by dsimp [c]; field_simp
    rw [show A = ldMatrix Z + T⁻¹ from rfl, smul_add, gram_ld, smul_smul, hcN, add_comm]
  have hy : Measurable y := ((continuous_toEuclideanLin Z).measurable.comp hβ).add hε
  have hbi := (HasLaw.mk hβ.aemeasurable hβl).hasGaussianLaw.integrable
  apply condition_statistic (y := y) (s := marginalEstimates Z)
    (g := toEuclideanLin A⁻¹) hy (by unfold marginalEstimates; fun_prop)
    (continuous_toEuclideanLin _).measurable
  have hlaw := condDistrib_linear_add_of_indepFun_precision hβ hε hind hΛ hσ hprior hεl Z
  filter_upwards [condExp_ae_eq_integral_condDistrib' hy hbi,
    ae_of_ae_map hy.aemeasurable hlaw] with ω he hl
  rw [he, hl, integral_id_multivariateGaussian, map_zero, zero_add, hprec, inv_scale hA hc]
  apply WithLp.ofLp_injective
  simp only [marginalEstimates, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_smul,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
  congr 1
  dsimp [c]
  field_simp

private lemma inv_pos_diag {M : ℕ} {d : Fin M → ℝ} (hd : ∀ j, 0 < d j) :
    (diagonal d)⁻¹ = diagonal (fun j => (d j)⁻¹) := by
  apply inv_eq_left_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  exact inv_mul_cancel₀ (hd j).ne'

private lemma unlinked_gain {M : ℕ} {φ : ℝ} {ψ : Fin M → ℝ} (hφ : 0 < φ)
    (hψ : ∀ j, 0 < ψ j) (v : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    toEuclideanLin (1 + (priorScale φ ψ)⁻¹)⁻¹ v j = (1 - shrinkageFactor φ (ψ j)) * v j := by
  have hd i := mul_pos hφ (hψ i)
  rw [priorScale, inv_pos_diag hd, ← diagonal_one, diagonal_add, inv_pos_diag (fun i =>
    add_pos one_pos (inv_pos.mpr (hd i)))]
  change (diagonal (fun i => (1 + (φ * ψ i)⁻¹)⁻¹) *ᵥ v.ofLp) j = _
  rw [mulVec_diagonal]
  congr 1
  change (1 + (φ * ψ j)⁻¹)⁻¹ = 1 - 1 / (1 + φ * ψ j)
  set t := φ * ψ j
  have ht : 0 < t := hd j
  rw [show 1 + t⁻¹ = (1 + t) / t by field_simp; ring, inv_div]
  field_simp
  ring

private lemma coordinate_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℕ} {β u : Ω → EuclideanSpace ℝ (Fin M)} (hβ : Integrable β μ) (hu : Measurable u)
    {φ : ℝ} {ψ : Fin M → ℝ} (hφ : 0 < φ) (hψ : ∀ j, 0 < ψ j)
    (h : condExp (.comap u inferInstance) μ β =ᵐ[μ]
      fun ω => toEuclideanLin (1 + (priorScale φ ψ)⁻¹)⁻¹ (u ω)) (j : Fin M) :
    condExp (.comap (fun ω => u ω j) inferInstance) μ (fun ω => β ω j) =ᵐ[μ]
      fun ω => (1 - shrinkageFactor φ (ψ j)) * u ω j := by
  let π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M => ℝ) j
  apply condition_statistic (y := u) (s := π) (g := fun x => (1 - shrinkageFactor φ (ψ j)) * x)
    hu π.continuous.measurable (by fun_prop)
  filter_upwards [(π.comp_condExp_comm (m := .comap u inferInstance) hβ).symm, h] with ω hω he
  exact hω.trans ((congrArg π he).trans (unlinked_gain hφ hψ _ j))

open Set Real

-- Density left after integrating out the rate, before applying the shrinkage map.
private noncomputable def scaleDensity (a b z : ℝ) : ℝ :=
  (Gamma (a + b) / (Gamma a * Gamma b)) * z ^ (a - 1) / (1 + z) ^ (a + b)

private lemma measurable_rate_pdf (a : ℝ) : Measurable fun p : ℝ × ℝ => gammaPDF a p.1 p.2 := by
  unfold gammaPDF gammaPDFReal
  exact (Measurable.ite (measurableSet_le measurable_const measurable_snd)
    (by fun_prop) measurable_const).ennreal_ofReal

-- For positive z, the two gamma factors leave a gamma integral in δ of shape a + b and rate 1 + z.
private lemma gamma_marginal_pos {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    ∫⁻ δ, gammaPDF a δ z ∂gammaMeasure b 1 = ENNReal.ofReal (scaleDensity a b z) := by
  let C := z ^ (a - 1) / (Gamma a * Gamma b)
  have hC : 0 ≤ C := div_nonneg (rpow_nonneg hz.le _) <|
    mul_nonneg (Gamma_pos_of_pos ha).le (Gamma_pos_of_pos hb).le
  have hδ : Measurable (fun δ => gammaPDF a δ z) :=
    (measurable_rate_pdf a).comp (measurable_id.prodMk measurable_const)
  have hpdf : Measurable (gammaPDF b 1) := (measurable_gammaPDFReal b 1).ennreal_ofReal
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hpdf hδ]
  have hprod : (fun δ => gammaPDF b 1 δ * gammaPDF a δ z) =ᵐ[volume]
      fun δ => ENNReal.ofReal C * ENNReal.ofReal
        (if 0 < δ then δ ^ (a + b - 1) * exp (-((1 + z) * δ)) else 0) := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with δ hne
    rcases lt_or_gt_of_ne hne with hd | hd
    · simp [gammaPDF_of_neg hd, hd.not_gt]
    rw [gammaPDF_of_nonneg hd.le, gammaPDF_of_nonneg hz.le, ite_eq_left hd, ← ENNReal.ofReal_mul hC,
      ← ENNReal.ofReal_mul (by positivity [Gamma_pos_of_pos hb])]
    congr 1
    rw [one_rpow, one_mul, show a + b - 1 = a + (b - 1) by ring, rpow_add hd,
      show -((1 + z) * δ) = -δ + -(δ * z) by ring, exp_add]
    dsimp [C]
    ring
  change ∫⁻ δ, gammaPDF b 1 δ * gammaPDF a δ z = _
  rw [lintegral_congr_ae hprod, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_rpow_mul_exp_neg_mul_Ioi (add_pos ha hb) (add_pos one_pos hz),
    ← ENNReal.ofReal_mul hC]
  congr 1
  unfold C scaleDensity
  ring

private lemma gamma_mixture {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (gammaMeasure b 1).bind (fun δ => gammaMeasure a δ) =
      (volume.restrict (Ioi 0)).withDensity (fun z => ENNReal.ofReal (scaleDensity a b z)) := by
  have := isProbabilityMeasure_gammaMeasure hb one_pos
  have hmeas (s : Set ℝ) (hs : MeasurableSet s) : Measurable fun δ => gammaMeasure a δ s := by
    simp_rw [gammaMeasure, withDensity_apply _ hs]
    exact (measurable_rate_pdf a).lintegral_prod_right'
  ext s hs
  rw [Measure.bind_apply hs (Measure.measurable_of_measurable_coe _ hmeas).aemeasurable,
    withDensity_apply _ hs, Measure.restrict_restrict hs]
  have hset (δ : ℝ) : gammaMeasure a δ s = ∫⁻ z in s, gammaPDF a δ z := withDensity_apply _ hs
  simp_rw [hset]
  rw [lintegral_lintegral_swap (measurable_rate_pdf a).aemeasurable, inter_comm s,
    ← setLIntegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with z hz
  rcases lt_or_gt_of_ne hz with hz | hz
  · simp [gammaPDF_of_neg hz, hz.not_gt]
  · rw [indicator_of_mem hz]
    exact gamma_marginal_pos ha hb hz

-- Inverse of the shrinkage map from positive local scales to the open unit interval.
private noncomputable def localScale (φ x : ℝ) : ℝ := (x⁻¹ - 1) / φ

private lemma localScale_eq {φ x : ℝ} (hx : 0 < x) :
    localScale φ x = (1 - x) / (φ * x) := by
  unfold localScale
  rw [show x⁻¹ - 1 = (1 - x) / x by field_simp]
  ring

private lemma shrink_localScale {φ : ℝ} (hφ : 0 < φ) (x : ℝ) :
    shrinkageFactor φ (localScale φ x) = x := by
  rw [shrinkageFactor, localScale, ← mul_div_assoc, mul_div_cancel_left₀ _ hφ.ne']
  simp

private lemma localScale_shrink {φ : ℝ} (hφ : 0 < φ) (z : ℝ) :
    localScale φ (shrinkageFactor φ z) = z := by
  simp [localScale, shrinkageFactor, hφ.ne']

private lemma localScale_deriv {φ x : ℝ} (hx : 0 < x) :
    HasDerivAt (localScale φ) (-(x ^ 2)⁻¹ / φ) x :=
  ((hasDerivAt_inv hx.ne').sub_const 1).div_const φ

private lemma density_substitution {a b φ x : ℝ} (hφ : 0 < φ) (hx : x ∈ Ioo 0 1) :
    |-(x ^ 2)⁻¹ / φ| * scaleDensity a b (localScale φ x) = tpbDensityReal a b φ x := by
  obtain ⟨hx, hx'⟩ := hx
  have h1 : 0 < 1 - x := sub_pos.mpr hx'
  have hd := mul_pos hφ hx
  have he : 0 < 1 + (φ - 1) * x := by nlinarith
  have heq : 1 + (1 - x) / (φ * x) = (1 + (φ - 1) * x) / (φ * x) := by
    field_simp
    ring
  rw [tpbDensityReal, ite_eq_left ⟨hx, hx'⟩, scaleDensity, localScale_eq hx, heq,
    div_rpow h1.le hd.le, div_rpow he.le hd.le, rpow_neg he.le, rpow_sub_one hd.ne',
    rpow_add hd, mul_rpow hφ.le hx.le (z := b), rpow_sub_one hx.ne', abs_div,
    abs_neg, abs_of_pos (by positivity), abs_of_pos hφ]
  field_simp

private lemma map_shrinkage {a b φ : ℝ} (ha : 0 < a) (hb : 0 < b) (hφ : 0 < φ) :
    Measure.map (shrinkageFactor φ) ((gammaMeasure b 1).bind (fun δ => gammaMeasure a δ)) =
      tpbMeasure a b φ := by
  have hm : Measurable (shrinkageFactor φ) := by unfold shrinkageFactor; fun_prop
  ext s hs
  let S := Ioo (0 : ℝ) 1 ∩ s
  have hS : MeasurableSet S := measurableSet_Ioo.inter hs
  have himage : localScale φ '' S = shrinkageFactor φ ⁻¹' s ∩ Ioi 0 := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hsx⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change shrinkageFactor φ (localScale φ x) ∈ s
        rwa [shrink_localScale hφ]
      · rw [mem_Ioi, localScale_eq hx.1]
        exact div_pos (sub_pos.mpr hx.2) (mul_pos hφ hx.1)
    · rintro ⟨hzs, hz⟩
      exact ⟨shrinkageFactor φ z, ⟨shrinkage_mem hφ hz, hzs⟩, localScale_shrink hφ z⟩
  have hinj : InjOn (localScale φ) S := (show Function.LeftInverse (shrinkageFactor φ)
    (localScale φ) from shrink_localScale hφ).injective.injOn
  rw [gamma_mixture ha hb, Measure.map_apply hm hs, withDensity_apply _ (hm hs),
    Measure.restrict_restrict (hm hs), ← himage, lintegral_image_eq_lintegral_abs_deriv_mul hS
      (fun x hx => (localScale_deriv hx.1.1).hasDerivWithinAt) hinj, tpbMeasure,
    withDensity_apply _ hs]
  have hsupp : (fun x => ENNReal.ofReal (tpbDensityReal a b φ x)) =
      (Ioo 0 1).indicator (fun x => ENNReal.ofReal (tpbDensityReal a b φ x)) := by
    funext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      change ¬(0 < x ∧ x < 1) at hx
      simp [tpbDensityReal, hx]
  conv_rhs => rw [hsupp, setLIntegral_indicator measurableSet_Ioo]
  apply setLIntegral_congr_fun hS
  intro x hx
  exact (ENNReal.ofReal_mul (abs_nonneg _)).symm.trans (congrArg _ (density_substitution hφ hx.1))

/-- **Posterior mean and TPB representation of the shrinkage factor** (PRS-CS):
in the Gaussian model `y = Z β + ε` with `β ~ N(0, (σ²/N) T)` and
`ε ~ N(0, σ² I)` independent, `T = diag(φψ)`, the posterior mean given the
marginal estimates `β̂ = Zᵀy / N` is `E[β | β̂] = (D + T⁻¹)⁻¹ β̂` with
`D = ZᵀZ / N`; each `τ_j = 1 / (1 + φ ψ_j)` lies in `(0, 1)`; when `D = I`
(unlinked markers) `E[β_j | β̂_j] = (1 - τ_j) β̂_j` for every `j`; and with
`ψ | δ ~ Gamma(a, rate δ)` and `δ ~ Gamma(b, rate 1)`, marginally over `δ` the
shrinkage factor `τ = 1 / (1 + φ ψ)` has the three-parameter beta law
`tpbMeasure a b φ`, which for `φ = 1` is `Beta(b, a)`. The TPB statement is for
one marker; the independence over `j` in the hierarchy is vacuous for the marginal law,
while for the posterior mean it is carried by the diagonal prior covariance and
the independence of `β` and `ε`. Ge et al. state the hierarchy with `G(α, β)` of
scale `β`; the TPB law needs the rate reading, as in Armagan–Dunson–Clyde, Proposition 1.

Sources: Ge et al., "Polygenic prediction via Bayesian regression and
continuous shrinkage priors", Nature Communications 10 (2019), 1776, Methods
"PRS-CS and PRS-CS-auto", Equations 5–11,
https://doi.org/10.1038/s41467-019-09718-5; Armagan, Dunson and Clyde,
"Generalized beta mixtures of Gaussians", Advances in Neural Information
Processing Systems 24 (2011). -/
public theorem posteriorMean_shrinkage_tpb
    (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Matrix (Fin N) (Fin M) ℝ)
    (β : Ω → EuclideanSpace ℝ (Fin M)) (ε : Ω → EuclideanSpace ℝ (Fin N))
    (hβ : Measurable β) (hε : Measurable ε) (hind : IndepFun β ε μ)
    (σ2 φ : ℝ) (ψ : Fin M → ℝ)
    (hσ2 : 0 < σ2) (hφ : 0 < φ) (hψ : ∀ j, 0 < ψ j)
    (hβl : μ.map β = multivariateGaussian 0 ((σ2 / (N : ℝ)) • priorScale φ ψ))
    (hεl : μ.map ε = multivariateGaussian 0 (σ2 • (1 : Matrix (Fin N) (Fin N) ℝ)))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (condExp (MeasurableSpace.comap
        (fun ω => marginalEstimates Z (toEuclideanLin Z (β ω) + ε ω)) inferInstance) μ β
      =ᵐ[μ] fun ω => toEuclideanLin
        ((MathlibExt.Biology.StatisticalGenetics.PolygenicRiskScore.ldMatrix Z +
          (priorScale φ ψ)⁻¹)⁻¹)
        (marginalEstimates Z (toEuclideanLin Z (β ω) + ε ω)))
    ∧ (∀ j, 0 < shrinkageFactor φ (ψ j) ∧ shrinkageFactor φ (ψ j) < 1)
    ∧ (MathlibExt.Biology.StatisticalGenetics.PolygenicRiskScore.ldMatrix Z = 1 →
        ∀ j, condExp (MeasurableSpace.comap
            (fun ω => (marginalEstimates Z (toEuclideanLin Z (β ω) + ε ω)) j) inferInstance)
            μ (fun ω => (β ω) j)
          =ᵐ[μ] fun ω => (1 - shrinkageFactor φ (ψ j)) *
            ((marginalEstimates Z (toEuclideanLin Z (β ω) + ε ω)) j))
    ∧ (Measure.map (shrinkageFactor φ)
        ((gammaMeasure b 1).bind (fun δ => gammaMeasure a δ)) = tpbMeasure a b φ)
    ∧ tpbMeasure a b 1 = betaMeasure b a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  have hT : (priorScale φ ψ).PosDef := PosDef.diagonal (fun j => mul_pos hφ (hψ j))
  have hbi := (HasLaw.mk hβ.aemeasurable hβl).hasGaussianLaw.integrable
  have hmean := score_mean hN Z hβ hε hind hσ2 hT hβl hεl
  refine ⟨hmean, fun j => shrinkage_mem hφ (hψ j), ?_, map_shrinkage ha hb hφ, unit_scale_beta a b⟩
  intro hD j
  apply coordinate_mean hbi (by unfold marginalEstimates; fun_prop) hφ hψ _ j
  simpa only [hD] using hmean

end WantedExt.Biology.StatisticalGenetics.PrsCsShrinkageTpbWanted
