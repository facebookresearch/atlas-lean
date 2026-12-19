/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

namespace InformationTheory

open MeasureTheory Real Filter Set

/-- **Uniform point density minimizes high-rate scalar distortion at a fixed entropy budget.**
Take a probability space describing a source draw, a finite differential entropy $h$ in nats,
and a real entropy budget $R$. For positive point density $L$ evaluated at the draw, the
high-rate entropy and distortion functionals are $h+E\log L$ and $E[L^{-2}]/12$. Among
admissible densities with the first functional at most $R$, the least distortion functional
is $\exp(2(h-R))/12$. It is attained exactly when $L=\exp(R-h)$ almost surely. Admissibility
requires almost-sure positivity and integrability of the log and inverse square. The same
optimization applies to any real entropy offset $h$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §24.1.5, (24.7) and the displays after it, p. 483, for the high-rate
entropy and distortion functionals, the Jensen lower bound and its attainment by the uniform
quantizer, i.e. a constant point density. The book states these approximately, with log and exp
to a generic common base, which includes the natural-log form used here. It does not state the
almost-sure equality case $L=\exp(R-h)$.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem entropy_budget_point_density {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h R : ℝ) :
    let L₀ := exp (R - h)
    let cost := fun L : Ω → ℝ => (∫ x, 1 / (L x) ^ 2 ∂μ) / 12
    let feasible := fun L : Ω → ℝ => (∀ᵐ x ∂μ, 0 < L x) ∧ Integrable (fun x => log (L x)) μ ∧
      Integrable (fun x => 1 / (L x) ^ 2) μ ∧ h + (∫ x, log (L x) ∂μ) ≤ R
    IsLeast {c | ∃ L, feasible L ∧ c = cost L} (exp (2 * (h - R)) / 12) ∧
      ∀ L, feasible L → (cost L = exp (2 * (h - R)) / 12 ↔ L =ᵐ[μ] (fun _ => L₀)) := by
  intro L₀ cost feasible
  let a := exp (2*(h-R)); have ap : 0<a := exp_pos _
  have exact0 : 1/L₀^2=a := by dsimp [L₀,a]; rw [one_div,← exp_nat_mul,← exp_neg]; congr 1; ring
  have ok : feasible (fun _ => L₀) := by
    refine ⟨ae_of_all _ fun _ => exp_pos _,integrable_const _,integrable_const _,?_⟩
    simp [L₀]
  have cv : cost (fun _ => L₀)=a/12 := by dsimp only [cost]; rw [exact0]; simp
  have analyze L (H : feasible L) : a/12 ≤ cost L ∧ (cost L=a/12 → L =ᵐ[μ] (fun _ => L₀)) := by
    let z := fun x => -2*(log (L x)-(R-h))
    let f := fun x => 1/(L x)^2-a*(1+z x)
    have ident x (hx : 0<L x) : 1/(L x)^2 = a*exp (z x) := by
      dsimp [a,z]
      rw [← exp_add,one_div,← exp_log hx,← exp_nat_mul,← exp_neg]
      congr 1
      rw [log_exp]
      ring
    have nn : 0 ≤ᵐ[μ] f := H.1.mono fun x hx => by
      dsimp [f]
      rw [ident x hx]
      nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (z x)) ap.le]
    have zi : Integrable z μ := (H.2.1.sub (integrable_const _)).const_mul _
    have ai : Integrable (fun x => a*(1+z x)) μ := ((integrable_const _).add zi).const_mul _
    have fi : Integrable f μ := H.2.2.1.sub ai
    have ez : 0 ≤ ∫ x, z x ∂μ := by
      dsimp only [z]
      rw [integral_const_mul,integral_sub H.2.1 (integrable_const _),integral_const]
      simp
      linarith [H.2.2.2]
    have ef : (∫ x, f x ∂μ) = (∫ x, 1/(L x)^2 ∂μ)-a*(1+∫ x, z x ∂μ) := by
      dsimp only [f]
      rw [integral_sub H.2.2.1 ai,integral_const_mul,integral_add (integrable_const _) zi]
      simp
    have lower := integral_nonneg_of_ae nn; rw [ef] at lower
    refine ⟨by dsimp only [cost]; nlinarith [mul_nonneg ap.le ez],?_⟩; intro eq
    have zero : ∫ x, f x ∂μ=0 := by
      dsimp only [cost] at eq
      rw [ef]
      nlinarith [mul_nonneg ap.le ez]
    have almost := (integral_eq_zero_iff_of_nonneg_ae nn fi).mp zero
    filter_upwards [almost,H.1] with x eq hx
    change 1/(L x)^2-a*(1+z x)=0 at eq; rw [ident x hx] at eq
    have eqz : z x=0 := by by_contra ne; nlinarith [mul_lt_mul_of_pos_left (add_one_lt_exp ne) ap]
    dsimp only [z] at eqz; rw [← exp_log hx]; congr 1; linarith
  refine ⟨⟨⟨_,ok,cv.symm⟩,fun _ ⟨L,H,e⟩ => e ▸ (analyze L H).1⟩,?_⟩
  intro L H; refine ⟨(analyze L H).2,?_⟩; intro eq
  exact (congrArg (· /12) (integral_congr_ae (eq.fun_comp (fun t : ℝ => 1/t^2)))).trans cv

end InformationTheory
