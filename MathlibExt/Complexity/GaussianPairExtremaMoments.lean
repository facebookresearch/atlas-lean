/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.BipowerVariation
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Real

/-- **The extrema of two correlated standard Gaussian projections have explicit moments.**
For a correlation $r\in[-1,1]$, take independent standard normals $u,v$, put $s=\sqrt{(1+r)/2}$ and
$t=\sqrt{(1-r)/2}$, and project to $su+tv$ and $su-tv$. Their maximum and minimum have means
$\pm\sqrt{(1-r)/\pi}$ and second moments one. Their squared separation has mean $2(1-r)$, including
at correlations $-1$ and $1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 11.6 and Fact 11.7, p. 330, specify correlated standard
Gaussians and their representation as projections onto two unit vectors. The expected maximum
and minimum, their second moments and mean squared range are proved here in a symmetric
two-projection representation, including both degenerate endpoints. -/
theorem gaussian_pair_extrema_moments (r : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    let μ := gaussianReal 0 1
    let E := fun (f : ℝ → ℝ → ℝ) => ∫ v : ℝ,(∫ u : ℝ,f u v ∂μ) ∂μ
    let s := sqrt ((1+r)/2)
    let t := sqrt ((1-r)/2)
    let X := fun u v : ℝ => s*u+t*v
    let Y := fun u v : ℝ => s*u-t*v
    let M := fun u v => max (X u v) (Y u v)
    let m := fun u v => min (X u v) (Y u v)
    E M=sqrt ((1-r)/π) ∧ E m= -sqrt ((1-r)/π) ∧
      E (fun u v => M u v^2)=1 ∧ E (fun u v => m u v^2)=1 ∧
      E (fun u v => (M u v-m u v)^2)=2*(1-r) := by
  intro μ E s t X Y M m
  have sn : 0≤(1+r)/2 := by linarith [hr.1]
  have tn : 0≤(1-r)/2 := by linarith [hr.2]
  have st : s^2=(1+r)/2 := sq_sqrt sn
  have tt : t^2=(1-r)/2 := sq_sqrt tn
  have tp : 0≤t := sqrt_nonneg _
  have id u v : M u v=s*u+t*|v| ∧ m u v=s*u-t*|v| := by
    dsimp only [M,m,X,Y]; rcases le_total 0 v with h|h
    · have l := mul_nonneg tp h
      rw [abs_of_nonneg h,max_eq_left (by linarith only [l]),min_eq_right (by linarith only [l])]
      exact ⟨rfl,rfl⟩
    · have l := mul_nonpos_of_nonneg_of_nonpos tp h
      rw [abs_of_nonpos h,max_eq_right (by linarith only [l]),min_eq_left (by linarith only [l])]
      constructor <;> ring
  have m0 : (∫ x : ℝ,x ∂μ)=0 := integral_id_gaussianReal
  have abs1 : (∫ x : ℝ,|x| ∂μ)=sqrt (2/π) := Martingale.integral_abs_gaussianReal
  have m2 : (∫ x : ℝ,x^2 ∂μ)=1 := by
    have e := variance_eq_integral (μ := μ) (X := fun x : ℝ => x) measurable_id.aemeasurable
    simpa [μ] using e.symm
  have i2 : MemLp (fun x : ℝ => x) 2 μ := memLp_id_gaussianReal 2
  have i1 := i2.integrable (by norm_num : 1 ≤ (2:ENNReal))
  have mean c : E (fun u v => s*u+c*|v|)=c*sqrt (2/π) := by
    have inner v : (∫ u : ℝ,s*u+c*|v| ∂μ)=c*|v| := by
      rw [integral_add (i1.const_mul _) (integrable_const _),integral_const_mul,m0]
      simp
    dsimp only [E]; simp_rw [inner]; rw [integral_const_mul,abs1]
  have second c : E (fun u v => (s*u+c*|v|)^2)=s^2+c^2 := by
    have inner v : (∫ u : ℝ,(s*u+c*|v|)^2 ∂μ)=s^2+c^2*v^2 := by
      have e u : (s*u+c*|v|)^2=s^2*u^2+(2*s*c*|v|)*u+c^2*v^2 := by rw [←sq_abs v]; ring
      have h1 : Integrable (fun u : ℝ => s^2*u^2) μ := i2.integrable_sq.const_mul _
      have h2 : Integrable (fun u : ℝ => (2*s*c*|v|)*u) μ := i1.const_mul _
      have hadd : Integrable (fun u : ℝ => s^2*u^2+(2*s*c*|v|)*u) μ := h1.add h2
      simp_rw [e]; rw [integral_add hadd (integrable_const (c^2*v^2)),integral_add h1 h2,
        integral_const_mul,integral_const_mul,m2,m0]; simp
    dsimp only [E]; simp_rw [inner]
    rw [integral_add (integrable_const _) (i2.integrable_sq.const_mul _),
      integral_const_mul,m2]; simp
  have scale : t*sqrt (2/π)=sqrt ((1-r)/π) := by rw [←sqrt_mul tn]; congr 1; ring
  have Mrep : M=fun u v => s*u+t*|v| := funext fun u => funext fun v => (id u v).1
  have mrep : m=fun u v => s*u+(-t)*|v| := by funext u v; rw [(id u v).2]; ring
  rw [Mrep,mrep,mean,mean,second,second,scale,neg_mul,scale]; simp only [neg_sq]
  have e u v : (s*u+t*|v|-(s*u+ -t*|v|))^2=4*t^2*v^2 := by rw [←sq_abs v]; ring
  simp_rw [e]; dsimp only [E]
  simp only [integral_const,probReal_univ,one_smul,integral_const_mul,m2]
  exact ⟨trivial,trivial,by linarith only [tt,st],by linarith only [tt,st],by linarith only [tt]⟩

end MathlibExt.Probability
