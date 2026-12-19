/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

private lemma preserve_mix (n : ℕ) (r c : ℝ) (norm : r ^ 2 + c ^ 2 = 1) :
    let E := EuclideanSpace ℝ (Fin n)
    let μ := stdGaussian E
    MeasurePreserving (fun z : E × E => r • z.1 + c • z.2) (μ.prod μ) μ := by
  intro E μ; refine ⟨by fun_prop,Measure.ext_of_charFun ?_⟩
  have ind := indepFun_prod (μ := μ) (ν := μ) (X := fun x : E => r • x) (Y := fun y : E => c • y)
    (by fun_prop) (by fun_prop)
  rw [IndepFun.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop) ind]
  funext t; rw [Pi.mul_apply,charFun_map_smul_comp measurable_fst.aemeasurable,
    charFun_map_smul_comp measurable_snd.aemeasurable,
    measurePreserving_fst.map_eq,measurePreserving_snd.map_eq]
  simp only [μ,charFun_stdGaussian, ← Complex.exp_add,norm_smul,Real.norm_eq_abs]; congr 1
  push_cast; have rc : (r:ℂ)^2+(c:ℂ)^2=1 := by exact_mod_cast norm
  rw [mul_pow,mul_pow]; norm_cast
  nlinarith only [congrArg (fun u : ℝ => u*‖t‖^2) norm,sq_abs r,sq_abs c]

/-- **Gaussian resampling contracts every probability norm.**
In $n$-dimensional standard Gaussian space fix $-1\le r\le1$. Let a real response have
finite probability $p$-norm for $1\le p\le\infty$. At a given input $x$, average the
response at $rx+\sqrt{1-r^2}\,z$ over a fresh standard Gaussian $z$. The resulting
response is again in $L^p$ and its norm is no greater than the original norm. At
$p=\infty$ both norms are essential suprema.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 11.15, p. 331. -/
theorem gaussian_resampling_contraction (n : ℕ) (r : Set.Icc (-1 : ℝ) 1) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (mem : MemLp f p (stdGaussian _)) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let U := fun x => ∫ z, f ((r:ℝ) • x + sqrt (1-(r:ℝ)^2) • z) ∂μ
    MemLp U p μ ∧ eLpNorm U p μ ≤ eLpNorm f p μ := by
  intro μ U
  let E := EuclideanSpace ℝ (Fin n); let c := sqrt (1-(r:ℝ)^2)
  have sum : (r:ℝ)^2+c^2=1 := by
    have H := mul_nonneg (sub_nonneg.mpr r.property.2)
      (show 0≤1+(r:ℝ) by linarith [r.property.1])
    rw [show c^2=1-(r:ℝ)^2 from sq_sqrt (by nlinarith only [H])]; ring
  let mix := fun z : E × E => (r:ℝ) • z.1+c • z.2
  have pres : MeasurePreserving mix (μ.prod μ) μ := preserve_mix n r c sum
  let h := f ∘ mix
  have H : MemLp h p (μ.prod μ) := mem.comp_measurePreserving pres
  have hi := H.integrable hp
  have ui : Integrable U μ := hi.integral_prod_left
  rcases eq_or_ne p ⊤ with top|fin
  · subst p; have b := Measure.ae_ae_of_ae_prod (pres.quasiMeasurePreserving.tendsto_ae.eventually
      (ae_le_lpNorm_exponent_top mem))
    have bound : ∀ᵐ x ∂μ, ‖U x‖ ≤ lpNorm f ⊤ μ := by
      filter_upwards [b] with x hx
      simpa using (norm_integral_le_of_norm_le_const (μ := μ) hx)
    refine ⟨memLp_top_of_bound ui.aestronglyMeasurable _ bound,?_⟩
    rw [eLpNorm_exponent_top ui.aestronglyMeasurable, ← ofReal_lpNorm mem]
    exact eLpNormEssSup_le_of_ae_bound bound
  · have pz : p ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<1) hp).ne'
    let s := p.toReal
    have s1 : 1≤s := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono fin hp
    let v := fun z : E × E => |h z|^s
    have vi : Integrable v (μ.prod μ) := H.integrable_norm_rpow pz fin
    have si := (integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1
    have svi := (integrable_prod_iff vi.aestronglyMeasurable).mp vi |>.1
    have bound : ∀ᵐ x ∂μ, |U x|^s ≤ ∫ z,v (x,z) ∂μ := by
      filter_upwards [si,svi] with x ix iv
      have one : |U x|≤∫ z,|h (x,z)| ∂μ := by
        change |∫ z,h (x,z) ∂μ| ≤ _
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := μ) (fun z => h (x,z))
      apply (rpow_le_rpow (abs_nonneg _) one (by linarith)).trans
      exact (convexOn_rpow s1).map_integral_le (continuous_rpow_const (by linarith)).continuousOn
        isClosed_Ici (Filter.Eventually.of_forall fun _ => abs_nonneg _) ix.abs iv
    have non : ∀ x,0≤|U x|^s := fun x => rpow_nonneg (abs_nonneg _) _
    have ui' : Integrable (fun x => |U x|^s) μ := vi.integral_prod_left.mono'
      ((continuous_rpow_const (show 0≤s by linarith)).comp_aestronglyMeasurable
        ui.aestronglyMeasurable.norm)
      (by simpa only [Real.norm_eq_abs,abs_of_nonneg (non _)] using bound)
    have UM : MemLp U p μ := (integrable_norm_rpow_iff ui.aestronglyMeasurable pz fin).mp ui'
    refine ⟨UM,(ENNReal.toReal_le_toReal UM.eLpNorm_ne_top mem.eLpNorm_ne_top).mp ?_⟩
    change lpNorm U p μ ≤ lpNorm f p μ
    rw [lpNorm_eq_integral_norm_rpow_toReal pz fin ui.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal pz fin mem.aestronglyMeasurable]
    apply rpow_le_rpow (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _) _ (by positivity)
    have l := integral_mono_ae ui' vi.integral_prod_left bound
    rw [← integral_prod v vi] at l
    have same : (∫ z,v z ∂μ.prod μ)=∫ x,|f x|^s ∂μ := by
      have m := (mem.integrable_norm_rpow pz fin).aestronglyMeasurable
      calc _ = ∫ x,|f x|^s ∂(Measure.map mix (μ.prod μ)) :=
               (integral_map pres.aemeasurable (by rw [pres.map_eq]; exact m)).symm
           _ = _ := by rw [pres.map_eq]
    rwa [same] at l

end MathlibExt.Complexity
