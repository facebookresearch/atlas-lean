/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The Box-Muller transform

If `U` and `V` are independent and uniform on `(0, 1)`, then
`X = √(-2 log U) cos(2πV)` and `Y = √(-2 log U) sin(2πV)` are independent standard Gaussian
random variables. This is the Box-Muller method for simulating Gaussian variables from uniform
ones.

## Main definitions

* `ProbabilityTheory.boxMuller`: the map `(u, v) ↦ √(-2 log u) (cos 2πv, sin 2πv)`.

## Main results

* `ProbabilityTheory.map_boxMuller`: the Box-Muller map sends the uniform law on `(0, 1)²` to the
  standard Gaussian law on `ℝ²`.
* `ProbabilityTheory.hasLaw_boxMuller`: the same for random variables: if `U` and `V` are
  independent and uniform on `(0, 1)`, then `boxMuller (U, V)` has the law
  `gaussianReal 0 1 ⊗ gaussianReal 0 1`, so its coordinates are independent standard Gaussians.

## Proof

Substitute `u = e^{-r²/2}` (`r > 0`) and `v = (θ + π) / 2π` (`θ ∈ (-π, π)`). The Jacobian is
`r e^{-r²/2} / 2π`, and the Box-Muller map becomes `(r, θ) ↦ -(r cos θ, r sin θ)`. Mathlib's change
of variables to polar coordinates (`lintegral_comp_polarCoord_symm`) turns the result into an
integral against the standard Gaussian density of `ℝ²`, which is invariant under `x ↦ -x`.

## References

* G. E. P. Box and M. E. Muller, "A note on the generation of random normal deviates", *Ann. Math.
  Statist.* 29(2) (1958), 610–611.
* S. Boisgérault, T. Romary, E. Chautru and P. Bernard, *Calcul Différentiel, Intégral et
  Stochastique* (CDIS), Mines Paris, chapter Probabilités V, "Box-Muller",
  <https://github.com/boisgera/CDIS> at commit `afa15a2`. The course's titles are licensed
  under CC BY-NC-SA 4.0.

The file is adapted from the archived `Atlas/CDISProbability/Code/ChapterV/BoxMuller.lean` at
revision `58bec24aac8a` (see `docs/provenance/cdis-probability-migration.md`).
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

namespace ProbabilityTheory

/-- **The Box-Muller map** $(u, v) \mapsto \sqrt{-2 \log u} \, (\cos 2\pi v, \sin 2\pi v)$ from
$\mathbb{R}^2$ to $\mathbb{R}^2$. It is meaningful for $u \in (0, 1]$; outside, the real
logarithm and square root take Mathlib's junk values. -/
noncomputable def boxMuller (w : ℝ × ℝ) : ℝ × ℝ :=
  (√(-2 * log w.1) * cos (2 * π * w.2), √(-2 * log w.1) * sin (2 * π * w.2))

/-- The Box-Muller map is measurable. -/
theorem measurable_boxMuller : Measurable boxMuller := by
  unfold boxMuller
  fun_prop

section Substitution

private lemma image_exp_neg_sq_Ioi : (fun r : ℝ ↦ exp (-r ^ 2 / 2)) '' Ioi 0 = Ioo 0 1 := by
  ext u
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨exp_pos _, ?_⟩
    rw [← exp_zero]
    exact exp_lt_exp.2 (by nlinarith)
  · rintro ⟨hu0, hu1⟩
    have hlog : log u < 0 := log_neg hu0 hu1
    refine ⟨√(-2 * log u), sqrt_pos.2 (by linarith), ?_⟩
    rw [sq_sqrt (by linarith), show -(-2 * log u) / 2 = log u by ring, exp_log hu0]

private lemma image_affine_Ioo : (fun θ : ℝ ↦ (θ + π) / (2 * π)) '' Ioo (-π) π = Ioo 0 1 := by
  ext v
  simp only [mem_image, mem_Ioo]
  have hπ : 0 < 2 * π := by positivity
  constructor
  · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
    exact ⟨div_pos (by linarith) hπ, (div_lt_one hπ).2 (by linarith)⟩
  · rintro ⟨hv0, hv1⟩
    refine ⟨2 * π * v - π, ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩, ?_⟩
    field_simp
    ring

/-- Substitution `u = e^{-r²/2}` on `]0,1[`. -/
private lemma lintegral_Ioo_eq_lintegral_Ioi (H : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioo 0 1, H u =
      ∫⁻ r in Ioi 0, ENNReal.ofReal (r * exp (-r ^ 2 / 2)) * H (exp (-r ^ 2 / 2)) := by
  rw [← image_exp_neg_sq_Ioi, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f' := fun r ↦ -(r * exp (-r ^ 2 / 2)))]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [abs_neg, abs_of_pos (mul_pos hr (exp_pos _))]
  · intro r _
    have hin : HasDerivAt (fun r : ℝ ↦ -r ^ 2 / 2) (-r) r := by
      convert (hasDerivAt_pow 2 r).neg.div_const 2 using 1
      ring
    refine (hin.exp.congr_deriv ?_).hasDerivWithinAt
    ring
  · intro r hr s hs hrs
    have h := exp_injective hrs
    have : r ^ 2 = s ^ 2 := by linarith
    exact (sq_eq_sq₀ (le_of_lt hr) (le_of_lt hs)).1 this

/-- Substitution `v = (θ + π) / 2π` on `]0,1[`. -/
private lemma lintegral_Ioo_eq_lintegral_Ioo_pi (G : ℝ → ℝ≥0∞) :
    ∫⁻ v in Ioo 0 1, G v =
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (1 / (2 * π)) * G ((θ + π) / (2 * π)) := by
  rw [← image_affine_Ioo, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun _ ↦ 1 / (2 * π))]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [abs_of_pos (by positivity)]
  · intro θ _
    refine (((hasDerivAt_id θ).add_const π).div_const (2 * π)).hasDerivWithinAt.congr_deriv ?_
    simp
  · intro a _ b _ hab
    have hπ : (2 * π) ≠ 0 := by positivity
    simp only at hab
    field_simp at hab
    linarith

/-- After the substitution the Box-Muller map is minus the polar-coordinates map. -/
private lemma boxMuller_subst {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    boxMuller (exp (-r ^ 2 / 2), (θ + π) / (2 * π)) = -polarCoord.symm (r, θ) := by
  have h2π : 2 * π * ((θ + π) / (2 * π)) = θ + π := by field_simp
  have hsq : √(-2 * log (exp (-r ^ 2 / 2))) = r := by
    rw [log_exp, show -2 * (-r ^ 2 / 2) = r ^ 2 by ring, sqrt_sq hr.le]
  simp only [boxMuller, h2π, hsq, cos_add_pi, sin_add_pi, polarCoord_symm_apply, Prod.neg_mk,
    mul_neg]

end Substitution

section Gaussian

/-- Density of the standard Gaussian on `ℝ²`. -/
private noncomputable def gaussianPDF2 (p : ℝ × ℝ) : ℝ≥0∞ :=
  gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2

private lemma measurable_gaussianPDF2 : Measurable gaussianPDF2 :=
  ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
    ((measurable_gaussianPDF 0 1).comp measurable_snd)

private lemma gaussianReal_prod_eq_withDensity :
    (gaussianReal 0 1).prod (gaussianReal 0 1) = volume.withDensity gaussianPDF2 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity (measurable_gaussianPDF 0 1)
    (measurable_gaussianPDF 0 1), Measure.volume_eq_prod]
  rfl

/-- In polar coordinates the density is `e^{-r²/2} / 2π`. -/
private lemma gaussianPDF2_polarCoord_symm (r θ : ℝ) :
    gaussianPDF2 (polarCoord.symm (r, θ)) = ENNReal.ofReal (exp (-r ^ 2 / 2) / (2 * π)) := by
  simp only [gaussianPDF2, gaussianPDF, polarCoord_symm_apply, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_mul_mul_comm, ← exp_add, ← mul_inv, mul_self_sqrt h2π, div_eq_inv_mul (exp _)]
  congr 2
  have := cos_sq_add_sin_sq θ
  linear_combination (-(r ^ 2) / 2) * this

private lemma map_neg_gaussianReal_prod :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p ↦ -p) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have h := Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1)
    (f := fun x : ℝ ↦ -x) (g := fun x : ℝ ↦ -x) measurable_neg measurable_neg
  rw [gaussianReal_map_neg, neg_zero] at h
  exact h.symm

end Gaussian

/-- The key identity: for every measurable `g ≥ 0`,
`∫_{]0,1[²} g(boxMuller w) dw = ∫ g(-x) γ₂(dx)`. -/
private lemma lintegral_boxMuller {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w in Ioo 0 1 ×ˢ Ioo 0 1, g (boxMuller w) =
      ∫⁻ x, g (-x) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hgT : Measurable (g ∘ boxMuller) := hg.comp measurable_boxMuller
  rw [Measure.volume_eq_prod, setLIntegral_prod (fun w ↦ g (boxMuller w)) hgT.aemeasurable]
  calc ∫⁻ u in Ioo 0 1, ∫⁻ v in Ioo 0 1, g (boxMuller (u, v))
      = ∫⁻ u in Ioo 0 1, ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal (1 / (2 * π)) * g (boxMuller (u, (θ + π) / (2 * π))) :=
        lintegral_congr fun u ↦ lintegral_Ioo_eq_lintegral_Ioo_pi _
    _ = ∫⁻ r in Ioi 0, ENNReal.ofReal (r * exp (-r ^ 2 / 2)) * ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal (1 / (2 * π)) *
            g (boxMuller (exp (-r ^ 2 / 2), (θ + π) / (2 * π))) :=
        lintegral_Ioo_eq_lintegral_Ioi _
    _ = ∫⁻ r in Ioi 0, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (r * exp (-r ^ 2 / 2)) *
          (ENNReal.ofReal (1 / (2 * π)) * g (-polarCoord.symm (r, θ))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun θ ↦ ?_
        rw [boxMuller_subst hr]
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
          (gaussianPDF2 (polarCoord.symm p) * g (-polarCoord.symm p)) := by
        rw [polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod]
        · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          refine lintegral_congr fun θ ↦ ?_
          have hr' : (0 : ℝ) < r := hr
          have key : ENNReal.ofReal (r * exp (-r ^ 2 / 2)) * ENNReal.ofReal (1 / (2 * π)) =
              ENNReal.ofReal r * ENNReal.ofReal (exp (-r ^ 2 / 2) / (2 * π)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr'.le]
            congr 1
            ring
          rw [gaussianPDF2_polarCoord_symm, smul_eq_mul, ← mul_assoc, ← mul_assoc, key]
        · refine Measurable.aemeasurable ?_
          refine ((measurable_fst.ennreal_ofReal).smul ?_)
          exact (measurable_gaussianPDF2.comp continuous_polarCoord_symm.measurable).mul
            (hg.comp continuous_polarCoord_symm.measurable.neg)
    _ = ∫⁻ x, gaussianPDF2 x * g (-x) :=
        lintegral_comp_polarCoord_symm (fun x ↦ gaussianPDF2 x * g (-x))
    _ = ∫⁻ x, g (-x) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        rw [gaussianReal_prod_eq_withDensity]
        exact (lintegral_withDensity_eq_lintegral_mul _ measurable_gaussianPDF2
          (hg.comp measurable_neg)).symm

/-- **Box-Muller transform, measure form.** The image under the Box-Muller map of Lebesgue
measure restricted to $(0, 1)^2$, the uniform law on the open unit square, is the standard
Gaussian law $\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ on $\mathbb{R}^2$. -/
theorem map_boxMuller :
    (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)).map boxMuller =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [lintegral_map hg measurable_boxMuller, lintegral_boxMuller hg,
    ← lintegral_map hg measurable_neg, map_neg_gaussianReal_prod]

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}

/-- **Box-Muller transform.** Let $U$ and $V$ be independent real random variables on a
probability space, each uniform on $(0, 1)$ (with law Lebesgue measure restricted to $(0, 1)$).
Then $(\sqrt{-2 \log U} \cos 2\pi V, \sqrt{-2 \log U} \sin 2\pi V)$ has the standard Gaussian
law $\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ on $\mathbb{R}^2$: its coordinates are
independent standard Gaussian random variables. -/
theorem hasLaw_boxMuller (hU : HasLaw U (volume.restrict (Ioo (0 : ℝ) 1)) P)
    (hV : HasLaw V (volume.restrict (Ioo (0 : ℝ) 1)) P) (hUV : IndepFun U V P) :
    HasLaw (fun ω ↦ boxMuller (U ω, V ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P where
  aemeasurable :=
    measurable_boxMuller.comp_aemeasurable (hU.aemeasurable.prodMk hV.aemeasurable)
  map_eq := by
    have hUV' := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 hUV
    rw [hU.map_eq, hV.map_eq, Measure.prod_restrict, ← Measure.volume_eq_prod] at hUV'
    rw [show (fun ω ↦ boxMuller (U ω, V ω)) = boxMuller ∘ (fun ω ↦ (U ω, V ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable measurable_boxMuller.aemeasurable
        (hU.aemeasurable.prodMk hV.aemeasurable), hUV', map_boxMuller]

end RandomVariables

end ProbabilityTheory
