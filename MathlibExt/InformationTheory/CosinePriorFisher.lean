/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace InformationTheory

open Real MeasureTheory Set
open scoped Topology Interval

/-- **The squared-cosine prior minimizes Fisher information on a bounded interval.**
For a real continuously differentiable amplitude $h$ vanishing at $-1$ and $1$, normalize
$\int_{-1}^1 h(x)^2\,dx=1$. The prior density $h^2$ has square-root Fisher information
$4\int_{-1}^1 h'(x)^2\,dx\ge\pi^2$. The bound is attained by the normalized density
$\cos^2(\pi x/2)$ on this interval. No symmetry condition is imposed on competing priors.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §29.2, (29.13) and the preceding variational formula, p. 580.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem cosine_prior_fisher :
    let ok := fun h g : ℝ → ℝ => (∀ x, HasDerivAt h (g x) x) ∧ Continuous g ∧
      h (-1) = 0 ∧ h 1 = 0 ∧ (∫ x in (-1 : ℝ)..1, h x ^ 2) = 1
    let J := fun g : ℝ → ℝ => 4 * ∫ x in (-1 : ℝ)..1, g x ^ 2
    let h₀ := fun x : ℝ => cos (π / 2 * x)
    let g₀ := fun x : ℝ => -(π / 2) * sin (π / 2 * x)
    IsLeast {r | ∃ h g, ok h g ∧ r = J g} (π ^ 2) ∧ ok h₀ g₀ ∧ J g₀ = π ^ 2 := by
  intro ok J h₀ g₀
  have lower h g (H : ok h g) : π^2 ≤ J g := by
    obtain ⟨der,cg,hl,hr,hn⟩ := H
    have ch : Continuous h := continuous_iff_continuousAt.mpr fun x => (der x).continuousAt
    have pos k (hk : k ∈ Ioo 0 (π/2)) x (hx : x ∈ Icc (-1:ℝ) 1) : 0<cos (k*x) := by
      apply cos_pos_of_mem_Ioo; constructor <;> nlinarith [hk.2,
        mul_nonneg hk.1.le (sub_nonneg.mpr hx.2),
        mul_nonneg hk.1.le (show 0≤x+1 by linarith [hx.1])]
    have lb k (hk : k ∈ Ioo 0 (π/2)) : 4*k^2 ≤ J g := by
      let A := fun x => k*tan (k*x)
      let dA := fun x => k^2/(cos (k*x))^2
      have d x (hx : x ∈ Icc (-1:ℝ) 1) : HasDerivAt A (dA x) x := by
        have hh := (((hasDerivAt_tan (pos k hk x hx).ne').comp x
          ((hasDerivAt_id x).const_mul k)).const_mul k)
        change HasDerivAt A _ x at hh
        convert hh using 1; dsimp only [dA,id_eq]; ring
      have da x (hx : x ∈ Icc (-1:ℝ) 1) : dA x = k^2+(A x)^2 := by
        dsimp [dA,A]; rw [tan_eq_sin_div_cos]; field_simp [(pos k hk x hx).ne']
        nlinarith [sin_sq_add_cos_sq (k*x)]
      let F := fun x => (h x)^2*A x
      let Z := fun x => 2*h x*g x*A x+(h x)^2*dA x
      have df x (hx : x ∈ Icc (-1:ℝ) 1) : HasDerivAt F (Z x) x := by
        have hh := ((der x).pow 2).mul (d x hx); change HasDerivAt F _ x at hh
        convert hh using 1; dsimp only [Z,Pi.pow_apply]; ring
      have ac : ContinuousOn A (Icc (-1:ℝ) 1) :=
        fun x hx => (d x hx).continuousAt.continuousWithinAt
      have dc : ContinuousOn dA (Icc (-1:ℝ) 1) := by
        dsimp [dA]; fun_prop (disch := exact fun x hx => pow_ne_zero 2 (pos k hk x hx).ne')
      have zc : ContinuousOn Z (Icc (-1:ℝ) 1) := by dsimp only [Z]; fun_prop
      have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1:ℝ)) (b := 1)
        (f := F) (f' := Z) (by simpa using df) (zc.intervalIntegrable_of_Icc (by norm_num))
      have zi : (∫ x in (-1:ℝ)..1, Z x)=0 := by simpa [F,hl,hr] using e
      have cmp : (∫ x in (-1:ℝ)..1, k^2*h x^2) ≤ (∫ x in (-1:ℝ)..1, g x^2+Z x) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          ((ch.pow 2).const_mul _ |>.intervalIntegrable _ _)
          (((cg.pow 2).continuousOn.add zc).intervalIntegrable_of_Icc (by norm_num))
        intro x hx
        change k^2*h x^2 ≤ g x^2+Z x; dsimp only [Z]; rw [da x hx]
        nlinarith [sq_nonneg (g x+h x*A x)]
      have gi : IntervalIntegrable (fun x => g x^2) volume (-1:ℝ) 1 :=
        (cg.pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul,hn,mul_one,
        intervalIntegral.integral_add gi (zc.intervalIntegrable_of_Icc (by norm_num)),
        zi,add_zero] at cmp
      dsimp only [J]; linarith
    have closed := closure_minimal
      (show Ioo 0 (π/2) ⊆ {k | 4*k^2 ≤ J g} from fun k hk => lb k hk)
      (isClosed_le (by fun_prop) continuous_const)
    rw [closure_Ioo (by linarith [pi_pos] : (0:ℝ) ≠ π/2)] at closed
    have lim := closed (right_mem_Icc.mpr (by positivity)); dsimp at lim; linarith
  have cosI : (∫ x in (-1:ℝ)..1, cos (π/2*x)^2)=1 := by
    have e := intervalIntegral.integral_comp_mul_left (fun x => cos x^2) (a := (-1:ℝ)) (b := 1)
      (show π/2≠0 by positivity)
    simpa [integral_cos_sq,cos_pi_div_two,cos_neg,sin_neg] using e
  have sinI : (∫ x in (-1:ℝ)..1, sin (π/2*x)^2)=1 := by
    have e := intervalIntegral.integral_comp_mul_left (fun x => sin x^2) (a := (-1:ℝ)) (b := 1)
      (show π/2≠0 by positivity)
    simpa [integral_sin_sq,cos_pi_div_two,cos_neg,sin_neg] using e
  have opt : ok h₀ g₀ := by
    refine ⟨fun x => ?_,by dsimp [g₀]; fun_prop,by simp [h₀],by simp [h₀],cosI⟩
    have hh := (hasDerivAt_cos (π/2*x)).comp x ((hasDerivAt_id x).const_mul (π/2))
    change HasDerivAt h₀ _ x at hh; convert hh using 1; dsimp [g₀]; ring
  have attain : J g₀=π^2 := by
    dsimp only [J,g₀]; simp_rw [mul_pow]; rw [intervalIntegral.integral_const_mul,sinI]; ring
  exact ⟨⟨⟨_,_,opt,attain.symm⟩,fun _ ⟨h,g,ok',e⟩ => e ▸ lower h g ok'⟩,opt,attain⟩

end InformationTheory
