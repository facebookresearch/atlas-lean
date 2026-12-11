/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory Real ProbabilityTheory Filter Set
open scoped Topology

private abbrev V n := EuclideanSpace ℝ (Fin n)
private noncomputable def blend {n} (r : ℝ) (p : V n × V n) := r • p.1 + sqrt (1-r^2) • p.2
private lemma stationary {n} (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    let μ := stdGaussian (V n)
    MeasurePreserving (blend r) (μ.prod μ) μ := by
  intro μ; let c := sqrt (1-r^2)
  have cs : c^2=1-r^2 := sq_sqrt (by nlinarith only [hr.1,hr.2,mul_self_le_mul_self hr.1 hr.2])
  let F (x : V n) := r • x; let G (x : V n) := c • x
  have mf : Measurable F := by fun_prop
  have mg : Measurable G := by fun_prop
  refine ⟨by unfold blend; fun_prop,?_⟩
  have eq : (μ.prod μ).map (blend r) = ((μ.map F).prod (μ.map G)).map (fun p => p.1+p.2) := by
    rw [Measure.map_prod_map _ _ mf mg,Measure.map_map (by fun_prop) (mf.prodMap mg)]; rfl
  rw [eq]; apply Measure.ext_of_charFun; funext z
  let _ : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (μ.map G) :=
    (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).2 inferInstance
  rw [charFun_map_add_prod_eq_mul]; simp only [Pi.mul_apply,F,G,charFun_map_smul,μ,
    charFun_stdGaussian, ← Complex.exp_add,norm_smul,Real.norm_eq_abs]
  congr 1; norm_cast; rw [mul_pow,mul_pow,sq_abs,sq_abs,cs]; ring

/-- **Gaussian resampling recovers an integrable test in mean absolute error.**
Let $f$ be an integrable real score under the standard Gaussian law in $n$ dimensions.
For each input $x$, average $f(rx+\sqrt{1-r^2}\,z)$ over an independent standard Gaussian
$z$. As the correlation $r$ approaches one from below, the mean absolute difference
between this average and $f(x)$ tends to zero under the original input law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 11.17, p. 331. -/
theorem gaussian_test_noise_continuity {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Integrable f (stdGaussian _)) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    Tendsto (fun r : ℝ => ∫ x, |(∫ z, f (r • x + sqrt (1-r^2) • z) ∂μ)-f x| ∂μ)
      (𝓝[<] 1) (𝓝 0) := by
  intro μ
  let P := μ.prod μ
  have near : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)] with r h1 h0
    exact ⟨h0.le,h1.le⟩
  apply Metric.tendsto_nhds.mpr; intro ε ep
  obtain ⟨g,dist,ig⟩ := hf.exists_boundedContinuous_integral_sub_le (show 0<ε/4 by positivity)
  let err (r : ℝ) (p : V n × V n) := |g (blend r p)-g p.1|
  have lim : Tendsto (fun r => ∫ p, err r p ∂P) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[<] (1 : ℝ)) (μ := P) (F := err)
      (f := fun _ => (0:ℝ)) (fun _ => 2*‖g‖)
      (.of_forall fun r => by dsimp only [err,blend]; fun_prop)
      (.of_forall fun r => .of_forall fun p => by
        rw [Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _)]; apply (abs_sub _ _).trans
        have A := g.norm_coe_le_norm (blend r p); have B := g.norm_coe_le_norm p.1
        rw [Real.norm_eq_abs] at A B; linarith)
      (integrable_const _) (.of_forall fun p => by
        have cont : ContinuousAt (fun r => err r p) 1 := by dsimp [err,blend]; fun_prop
        simpa [err,blend] using cont.tendsto.mono_left nhdsWithin_le_nhds)
    simpa using h
  filter_upwards [near,lim.eventually (gt_mem_nhds (show 0<ε/2 by positivity))] with r hr hsmall
  have mp : MeasurePreserving (blend r) P μ := stationary r hr
  have mf := mp.integrable_comp_of_integrable hf; have mg := mp.integrable_comp_of_integrable ig
  have ma := mp.integrable_comp_of_integrable (hf.sub ig).norm
  have fst : MeasurePreserving Prod.fst P μ := measurePreserving_fst
  have mb := fst.integrable_comp_of_integrable (hf.sub ig).norm
  let U (x : V n) := ∫ z, f (blend r (x,z)) ∂μ
  have joint : Integrable (fun p : V n × V n => f (blend r p)-f p.1) P :=
    mf.sub (fst.integrable_comp_of_integrable hf)
  have bound : (∫ x,|U x-f x| ∂μ) ≤ ∫ p,|f (blend r p)-f p.1| ∂P := by
    change _ ≤ ∫ p, ‖f (blend r p)-f p.1‖ ∂(μ.prod μ)
    rw [integral_prod _ joint.norm]
    apply integral_mono_ae (mf.integral_prod_left.sub hf).norm joint.norm.integral_prod_left
    filter_upwards [mf.prod_right_ae] with x mx
    change Integrable (fun y => f (blend r (x,y))) μ at mx
    change |U x-f x| ≤ ∫ z, |f (blend r (x,z))-f x| ∂μ
    rw [show U x-f x=∫ z,f (blend r (x,z))-f x ∂μ by
      rw [integral_sub mx (integrable_const _),integral_const,probReal_univ,one_smul]]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := μ) (fun z => f (blend r (x,z))-f x)
  have Eg : Integrable (err r) P := (mg.sub (fst.integrable_comp_of_integrable ig)).norm
  have upper := integral_mono joint.norm ((ma.add Eg).add mb) (fun p => by
    change |f (blend r p)-f p.1| ≤ |f (blend r p)-g (blend r p)|+|g (blend r p)-g p.1|+|f p.1-g p.1|
    exact le_trans (abs_sub_le _ _ _) (by
      linarith only [abs_sub_le (g (blend r p)) (g p.1) (f p.1),
        abs_sub_comm (g p.1) (f p.1)]))
  have add₁ := integral_add (ma.add Eg) mb
  have add₂ := integral_add ma Eg
  simp only [Pi.add_apply,Function.comp_apply] at add₁ add₂ upper
  rw [add₁,add₂] at upper
  have same (T : V n × V n → V n) (m : MeasurePreserving T P μ) :
      (∫ p, ‖(f-g) (T p)‖ ∂P) = ∫ x, ‖f x-g x‖ ∂μ := by
    let h (x : V n) := ‖f x-g x‖
    change (∫ p,h (T p) ∂P) = ∫ x,h x ∂μ
    have mh : AEStronglyMeasurable h (P.map T) := by
      rw [m.map_eq]; exact (hf.sub ig).norm.aestronglyMeasurable
    rw [← integral_map m.aemeasurable mh,m.map_eq]
  change (∫ p,|f (blend r p)-f p.1| ∂P) ≤ _ at upper
  rw [same _ mp,same _ (measurePreserving_fst (μ := μ) (ν := μ))] at upper
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  change (∫ x, |U x-f x| ∂μ)<ε; linarith only [bound,upper,dist,hsmall]

end MathlibExt.Complexity
