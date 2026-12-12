/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Set

/-- **An upper-tail binary quantizer is optimal at prescribed Gaussian output mass.**
For the standard normal fix a threshold with upper-tail mass $p$ strictly between zero and
one. Among measurable cells of mass $p$ assigned the larger of two ordered reports, the
upper tail with both conditional means as reports minimizes squared error. Excess error is
the sum of the two mass-weighted squared report deviations and twice the report separation
times the first moment lost by exchanging the tail for the proposed cell. That moment loss
is nonnegative, including when the reports coincide.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density and
distribution. The optimal two ordered reconstruction levels and decision set at prescribed
upper-cell probability, with a quantitative excess-risk decomposition against any admissible
measurable cell, are proved here. -/
theorem gaussian_fixed_mass_quantizer (t : ℝ) :
    let G := gaussianReal 0 1
    let H := Ioi t
    let p := G.real H
    let m := fun E : Set ℝ => ∫ x in E,x ∂G
    let lo := m Hᶜ/(1-p)
    let hi := m H/p
    let loss := fun (E : Set ℝ) (a b : ℝ) => (∫ x in Eᶜ,(x-a)^2 ∂G)+(∫ x in E,(x-b)^2 ∂G)
    0<p → p<1 → lo≤hi ∧ ∀ E,MeasurableSet E → G.real E=p →
      m E≤m H ∧ ∀ a b : ℝ,a≤b →
        loss E a b-loss H lo hi=(1-p)*(a-lo)^2+p*(b-hi)^2+2*(b-a)*(m H-m E) ∧
          loss H lo hi≤loss E a b := by
  classical
  intro G H p m lo hi loss hp h1
  have ht : MeasurableSet H := measurableSet_Ioi
  have id1 : Integrable (fun x : ℝ => x) G := (memLp_id_gaussianReal 2).integrable (by norm_num)
  have id2 : Integrable (fun x : ℝ => x^2) G := (memLp_id_gaussianReal 2).integrable_sq
  have cmp (E : Set ℝ) (he : MeasurableSet E) : G.real Eᶜ=1-G.real E := by
    rw [measureReal_compl he,probReal_univ]
  have mom (E : Set ℝ) (he : MeasurableSet E) : m E+m Eᶜ=0 := by
    dsimp only [m]; rw [integral_add_compl he id1]; exact integral_id_gaussianReal
  have first (E : Set ℝ) (he : MeasurableSet E) : m E-G.real E*t≤m H-p*t := by
    let f := fun x : ℝ => x-t
    have fi : Integrable f G := id1.sub (integrable_const _)
    have bound x : E.indicator f x≤H.indicator f x := by
      by_cases y : x∈E <;> by_cases u : x∈H
      · simp [y,u]
      · simpa [y,u,f] using (le_of_not_gt u : x≤t)
      · simpa [y,u,f] using (le_of_lt u : t≤x)
      · simp [y,u]
    have e := integral_mono (fi.indicator he) (fi.indicator ht) bound
    rw [integral_indicator he,integral_indicator ht] at e
    dsimp only [f] at e
    simpa only [integral_sub id1.integrableOn (integrable_const _),
      setIntegral_const,smul_eq_mul] using e
  have loeq : lo*(1-p)=m Hᶜ := div_mul_cancel₀ _ (sub_pos.mpr h1).ne'
  have hieq : hi*p=m H := div_mul_cancel₀ _ hp.ne'
  have below : lo≤t := by
    apply (div_le_iff₀ (sub_pos.mpr h1)).mpr
    have e := setIntegral_mono_on (μ := G) id1.integrableOn (integrable_const t) ht.compl
      (fun x (hx : x∉H) => le_of_not_gt hx)
    simpa only [setIntegral_const,smul_eq_mul,cmp H ht,mul_comm t] using e
  have above : t≤hi := by
    apply (le_div_iff₀ hp).mpr
    have e := setIntegral_mono_on (μ := G) (integrable_const t) id1.integrableOn ht
      (fun x hx => le_of_lt hx)
    simpa only [setIntegral_const,smul_eq_mul,mul_comm t] using e
  have sq (E : Set ℝ) (a : ℝ) : (∫ x in E,(x-a)^2 ∂G)=
      (∫ x in E,x^2 ∂G)-2*a*m E+G.real E*a^2 := by
    simp_rw [show ∀ x : ℝ,(x-a)^2=x^2-(2*a)*x+a^2 from fun _ => by ring]
    have i : Integrable (fun x : ℝ => x^2-2*a*x) (G.restrict E) :=
      id2.integrableOn.sub (id1.integrableOn.const_mul (2*a))
    rw [integral_add i (integrable_const (a^2)),integral_sub id2.integrableOn
      (show Integrable (fun x : ℝ => 2*a*x) (G.restrict E) from id1.integrableOn.const_mul _),
      integral_const_mul,setIntegral_const,smul_eq_mul]
  have risk E (he : MeasurableSet E) a b : loss E a b=(∫ x,x^2 ∂G)-2*a*m Eᶜ-2*b*m E+
        (1-G.real E)*a^2+G.real E*b^2 := by
    dsimp only [loss]; rw [sq,sq,cmp E he]; linear_combination integral_add_compl he id2
  refine ⟨below.trans above,?_⟩; intro E he mass
  have momle := first E he; rw [mass] at momle; have le : m E≤m H := by linarith only [momle]
  refine ⟨le,?_⟩; intro a b ab
  have gap : loss E a b-loss H lo hi=(1-p)*(a-lo)^2+p*(b-hi)^2+2*(b-a)*(m H-m E) := by
    rw [risk E he,risk H ht,mass]; change _-( _-2*lo*m Hᶜ-2*hi*m H+(1-p)*lo^2+p*hi^2)=_
    linear_combination (2*a-2*lo)*loeq+(2*b-2*hi)*hieq+2*a*(mom H ht)-2*a*(mom E he)
  exact ⟨gap,sub_nonneg.mp (gap ▸ add_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr h1.le) (sq_nonneg _))
      (mul_nonneg hp.le (sq_nonneg _)))
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ab)) (sub_nonneg.mpr le)))⟩

end MathlibExt.Probability
