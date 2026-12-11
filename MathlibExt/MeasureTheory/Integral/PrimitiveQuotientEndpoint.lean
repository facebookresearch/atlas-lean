/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# The endpoint obstruction for dividing a primitive by its argument

A nonzero limiting value gives the quotient a reciprocal tail, which cannot be Lebesgue
integrable. On $[1,\infty)$ the elementary primitive $1-1/x$ has just this behavior despite
its bounded, continuous and integrable derivative.
-/

public section

open Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace Real

/-- **Integrability of a quotient by the argument forces a finite limit to be zero.**
Let $f:\mathbb R\to\mathbb R$ tend to a finite limit $c$ at $+\infty$. If $x\mapsto f(x)/x$
is Lebesgue integrable on $[a,\infty)$ for some real $a$, then $c=0$.

Source: derived here by comparison with the reciprocal. The endpoint counterexample is posed
as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §15.5,
Exercise 15.18, p. 157, https://bass.math.uconn.edu/. -/
theorem limit_eq_zero_of_integrableOn_div_id {f : ℝ → ℝ} {a c : ℝ} (hf : Tendsto f atTop (𝓝 c))
    (hi : IntegrableOn (fun x ↦ f x / x) (Ici a)) : c = 0 := by
  by_contra hc
  have hcmp : (fun x : ℝ ↦ c / x) =O[atTop] (fun x ↦ f x / x) :=
    (((isEquivalent_const_iff_tendsto hc).mpr hf).symm.div
      (show (fun x : ℝ ↦ x) ~[atTop] (fun x ↦ x) from IsEquivalent.refl)).isBigO
  obtain ⟨s, hs, hsi⟩ := hcmp.integrableAtFilter (μ := volume)
    ⟨univ, univ_mem, (measurable_const.div measurable_id).aestronglyMeasurable⟩
    ⟨Ici a, Ici_mem_atTop a, hi⟩
  obtain ⟨b, hb⟩ := eventually_atTop.mp hs
  have hbint : IntegrableOn (fun x : ℝ ↦ c / x) (Ici b) := hsi.mono_set fun x hx ↦ hb x hx
  apply not_integrableOn_Ici_inv (a := b)
  simpa only [IntegrableOn, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] using
    hbint.const_mul c⁻¹

/-- **An integrable derivative need not give an integrable quotient on the half-line.**
There is a measurable real function $f$ on $[1,\infty)$ with $f(1)=0$ and a continuous,
bounded, Lebesgue integrable derivative there, yet $x\mapsto f(x)/x$ is not integrable on
that half-line. The witness is globally measurable and has a two-sided derivative at $1$, so its
restriction has the required right derivative there.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §15.5, Exercise 15.18, p. 157, https://bass.math.uconn.edu/. The hint on p. 443
uses a logarithmic derivative profile. The alternative witness $1-1/x$ is derived here. -/
theorem exists_integrable_derivative_not_integrable_div_id :
    ∃ f d : ℝ → ℝ, Measurable f ∧ f 1 = 0 ∧ (∀ x ∈ Ici (1 : ℝ), HasDerivAt f (d x) x) ∧
      ContinuousOn d (Ici 1) ∧ (∃ M : ℝ, ∀ x ∈ Ici (1 : ℝ), |d x| ≤ M) ∧
      IntegrableOn d (Ici 1) ∧ ¬IntegrableOn (fun x ↦ f x / x) (Ici 1) := by
  refine ⟨fun x ↦ 1 - x⁻¹, fun x ↦ (x ^ 2)⁻¹, measurable_const.sub measurable_inv, by simp,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h := (hasDerivAt_inv (zero_lt_one.trans_le hx).ne').const_sub (1 : ℝ)
    simpa using h
  · exact (continuous_id.pow 2).continuousOn.inv₀ fun x hx ↦
      pow_ne_zero _ (zero_lt_one.trans_le hx).ne'
  · refine ⟨1, fun x hx ↦ ?_⟩
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hx)
  · apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (c := 1) zero_lt_one
    apply h.congr_fun _ measurableSet_Ioi
    intro x hx
    change x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹
    rw [rpow_neg (zero_lt_one.trans hx).le, rpow_two]
  · intro hi
    have ht : Tendsto (fun x : ℝ ↦ 1 - x⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub 1
    exact one_ne_zero (limit_eq_zero_of_integrableOn_div_id ht hi)

end Real
