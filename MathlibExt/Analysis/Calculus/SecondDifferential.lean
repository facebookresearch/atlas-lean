/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Second differentials under changes of parameters

Both directions are kept explicit, so no symmetry argument or factor of two is needed.
-/

@[expose] public section

open Filter ContinuousLinearMap
open scoped Topology

namespace SecondDifferential

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- At a point `x` where `f` is twice continuously differentiable and `g` is twice
continuously differentiable at `f x`, the mixed second differential of their composite in
any two directions is the sum of the outer Hessian on the two first variations and the outer
first differential on the inner second variation.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (26)–(38), doi:10.1111/2041-210X.12179.
The bilinear form of their coordinate identity is derived here. -/
theorem comp_apply {f : E → F} {g : F → G} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g (f x)) (h k : E) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x h k =
      fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x h) (fderiv ℝ f x k) +
        fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x h k) := by
  have df := hf.differentiableAt (by norm_num)
  have df' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have dg' := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have e : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y) := by
    filter_upwards [hf.eventually (by simp), df.continuousAt (hg.eventually (by simp))]
      with y hy hz
    change ContDiffAt ℝ 2 g (f y) at hz
    exact fderiv_comp y (hz.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  rw [e.fderiv_eq]
  erw [fderiv_clm_comp (c := (fderiv ℝ g) ∘ f) (d := fderiv ℝ f) (dg'.comp x df) df']
  change _ + fderiv ℝ ((fderiv ℝ g) ∘ f) x h (fderiv ℝ f x k) = _
  rw [fderiv_comp x dg' df]
  exact add_comm _ _

/-- For a twice continuously differentiable real-valued function at `x` with positive value,
its logarithm has second differential `D²f(h,k)/f - Df(h) Df(k)/f²` in any two directions.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (42) and (44), doi:10.1111/2041-210X.12179. -/
theorem log_apply {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hx : 0 < f x)
    (h k : E) : fderiv ℝ (fderiv ℝ (fun y => Real.log (f y))) x h k =
      fderiv ℝ (fderiv ℝ f) x h k / f x - fderiv ℝ f x h * fderiv ℝ f x k / (f x) ^ 2 := by
  have df := hf.differentiableAt (by norm_num)
  have df' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have e : fderiv ℝ (fun y => Real.log (f y)) =ᶠ[𝓝 x] fun y => (f y)⁻¹ • fderiv ℝ f y := by
    filter_upwards [hf.eventually (by simp), df.continuousAt.eventually_ne hx.ne'] with y hy hn
    exact fderiv.log (hy.differentiableAt (by norm_num)) hn
  have di := (hasDerivAt_inv hx.ne').comp_hasFDerivAt x df.hasFDerivAt
  rw [e.fderiv_eq]
  erw [(di.smul df'.hasFDerivAt).fderiv]
  simp [ContinuousLinearMap.smulRight_apply, div_eq_mul_inv]
  ring

end SecondDifferential
