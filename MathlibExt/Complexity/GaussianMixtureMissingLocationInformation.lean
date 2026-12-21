/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WeightedGaussianObservation
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

/-- **Hiding Gaussian component labels costs precisely the posterior variance of their centers.**
Take a nonempty finite Gaussian mixture with positive weights summing to one and unit
component variance. Under a common location shift, Fisher information is the integral of the
squared density derivative divided by the density. Its deficit from one equals the average
posterior variance of the center. The deficit vanishes precisely when all centers coincide.
Writing $f$ for the mixture density and $b(x)$ for the posterior mean of the center given the
observation $x$, we also have $f'(x)/f(x)=b(x)-x$ for every real $x$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, gives the standard Gaussian density. The exact
loss of location Fisher information from hiding a finite Gaussian component label of unit
component variance, and the strictness criterion, are proved here. -/
theorem gaussian_mixture_missing_location_information {I : Type*} [Fintype I] [Nonempty I]
    (w m : I → ℝ) (hw : ∀ i, 0 < w i) (mass : (∑ i, w i) = 1) :
    let k := fun i x => w i*gaussianPDFReal (m i) 1 x
    let f := fun x => ∑ i,k i x
    let b := fun x => (∑ i,k i x*m i)/f x
    let lost := fun x => ∑ i,k i x*(m i-b x)^2
    let J := ∫ x : ℝ,(deriv f x)^2/f x
    J+(∫ x : ℝ,lost x)=1 ∧ (J=1 ↔ ∀ i j,m i=m j) ∧
      (∀ x,deriv f x/f x=b x-x) := by
  classical
  intro k f b lost J
  have pos i x : 0<k i x := mul_pos (hw i) (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have pf x : 0<f x := sum_pos (fun i _ => pos i x) univ_nonempty
  have dk i x : HasDerivAt (k i) (k i x*(m i-x)) x := by
    simpa only [k,NNReal.coe_one,div_one,mul_left_comm,mul_assoc,mul_comm] using
      (hasDerivAt_gaussianPDFReal_argument (m i) 1 x).const_mul (w i)
  have ck i : Continuous (k i) := continuous_iff_continuousAt.mpr fun x => (dk i x).continuousAt
  have cf : Continuous f := continuous_finsetSum _ fun i _ => ck i
  have cb : Continuous b := (continuous_finsetSum _ fun i _ => (ck i).mul continuous_const).div cf
    (fun x => (pf x).ne')
  have cl : Continuous lost := continuous_finsetSum _ fun i _ =>
    (ck i).mul ((continuous_const.sub cb).pow 2)
  have center x : (∑ i,k i x*m i)=f x*b x := by dsimp only [b]; field_simp [(pf x).ne']
  have derivF x : deriv f x=f x*(b x-x) := by
    rw [(HasDerivAt.fun_sum (fun i (_ : i∈univ) => dk i x)).deriv]
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul,center]; dsimp only [f]
  let C := fun x => ∑ i,k i x*(x-m i)^2
  have split x : C x=f x*(b x-x)^2+lost x := by
    have localEq i : k i x*(x-m i)^2=k i x*(b x-x)^2+k i x*(m i-b x)^2+
        2*(b x-x)*(k i x*m i-k i x*b x) := by ring
    dsimp only [C,lost]
    simp_rw [localEq,sum_add_distrib,←sum_mul,←mul_sum,sum_sub_distrib,←sum_mul,center]
    change _=f x*_+_; ring
  have non x : 0≤lost x := sum_nonneg fun i _ => mul_nonneg (pos i x).le (sq_nonneg _)
  have calcInt i : Integrable (fun x => k i x*(x-m i)^2) ∧ (∫ x,k i x*(x-m i)^2)=w i := by
    let μ := gaussianReal (m i) 1
    have G : Integrable (fun x : ℝ => (x-m i)^2) μ := by
      have e := (memLp_id_gaussianReal (μ := m i) (v := 1) 2).sub (memLp_const (m i))
      exact e.integrable_sq
    have gi := G; dsimp only [μ] at gi; rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at gi
    have den := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun x => gaussianPDF_lt_top)).mp gi
    have h : Integrable (fun x => gaussianPDFReal (m i) 1 x*(x-m i)^2) := by
      simpa only [toReal_gaussianPDF,smul_eq_mul] using den
    have second : (∫ x,(x-m i)^2 ∂μ)=1 := by
      have z := variance_fun_id_gaussianReal (μ := m i) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at z; exact z
    refine ⟨by simpa only [k,mul_assoc] using h.const_mul (w i),?_⟩
    dsimp only [k]; simp_rw [mul_assoc,integral_const_mul]
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at second
    simpa only [smul_eq_mul,second,mul_one] using congrArg (w i*·) second
  have ci : Integrable C := integrable_finsetSum _ fun i _ => (calcInt i).1
  have tot : (∫ x,C x)=1 := by
    dsimp only [C]; rw [integral_finsetSum _ fun i _ => (calcInt i).1]
    simpa only [(calcInt _).2] using mass
  have li : Integrable lost := ci.mono' cl.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (non x),split]
    linarith only [mul_nonneg (pf x).le (sq_nonneg (b x-x))])
  have point x : (deriv f x)^2/f x=C x-lost x := by rw [derivF,split]; field_simp [(pf x).ne']; ring
  have ident : J+(∫ x,lost x)=1 := by dsimp only [J]; simp_rw [point,integral_sub ci li,tot]; ring
  refine ⟨ident,⟨?_,?_⟩,fun x => by rw [derivF]; field_simp [(pf x).ne']⟩
  · intro unit; have zero : lost 0=0 := by
      by_contra ne
      have positive := integral_pos_of_integrable_nonneg_ne_zero cl li non ne; linarith
    have each i : m i=b 0 := by
      have le := single_le_sum (s := univ)
        (fun j _ => mul_nonneg (pos j 0).le (sq_nonneg (m j-b 0))) (mem_univ i)
      change _≤lost 0 at le; rw [zero] at le
      have := nonpos_of_mul_nonpos_right le (pos i 0); nlinarith only [this,sq_nonneg (m i-b 0)]
    exact fun i j => (each i).trans (each j).symm
  · intro same; let i := Classical.choice (inferInstance : Nonempty I)
    have equal x : b x=m i := by
      dsimp only [b]; simp_rw [same _ i,←sum_mul]; change f x*m i/f x=_; field_simp [(pf x).ne']
    have zero x : lost x=0 := by dsimp only [lost]; simp [equal,same _ i]
    simpa only [zero,integral_zero,add_zero] using ident

end MathlibExt.Probability
