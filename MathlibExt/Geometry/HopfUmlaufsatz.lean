/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Geometry/HopfUmlaufsatz.lean` (leanprover/lean-eval,
https://github.com/leanprover/lean-eval), problem `hopf_umlaufsatz`, at commit
38361be884302c7edce1908c4aef8296eb2cb27e (manifest `manifests/problems/hopf_umlaufsatz.toml`,
rev 1, submitter Kim Morrison, status archived): the definitions `Plane`, `period`, `velocity`,
`det2`, `signedArea`, `IsPositiveSimpleClosedUnitSpeedCurve`, `IsTangentAngleLift`,
`signedCurvature` and `totalCurvature` and the statement of `hopf_umlaufsatz`, with the
docstrings and comments they had in the former wanted module
`WantedExt/Geometry/HopfUmlaufsatzWanted.lean`.
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison
Licensed under the Apache License, Version 2.0 (the "License"); you may not use these portions
except in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License. lean-eval ships no `NOTICE` file.

Modification notice (Apache License 2.0, Section 4). Changes made: converted each
`@[eval_problem]` theorem into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with `Batteries.Util.ProofWanted`, inlined any
`LeanEval` helper modules, and placed the declarations in the
`MathlibExt.Geometry.HopfUmlaufsatzWanted` namespace. Mathematical statements are unchanged.
Later change (ATLAS, 2026): the `theorem_wanted` was proved and the declarations moved from
`WantedExt/Geometry/HopfUmlaufsatzWanted.lean` to this `MathlibExt` module with unchanged names,
statements and docstrings, and the imports of `Batteries.Util.ProofWanted` and of all of Mathlib
were replaced by narrower Mathlib imports.

The rest of this file is new ATLAS work, not adapted from lean-eval: the proof of
`hopf_umlaufsatz`, the private lemmas it uses, the module documentation and the linter options.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Topology.Homotopy.Lifting
import MathlibExt.Geometry.RotationIndex

/-!
# The Hopf Umlaufsatz (theorem of turning tangents)

`hopf_umlaufsatz`: a positively oriented simple closed unit-speed plane curve
has total signed curvature `2π`. Trusted helpers (`signedArea`, `signedCurvature`,
`totalCurvature`, `IsPositiveSimpleClosedUnitSpeedCurve`, `IsTangentAngleLift`,
…) are non-holes. Mathlib has no turning-tangents theorem.
Category-(b) candidate from §170 of the Knill survey.

## Main results

* `hopf_umlaufsatz`: let `r : ℝ → ℝ²` be continuously differentiable, `2π`-periodic, injective on
  `[0, 2π)`, of unit speed and of positive signed area, and let `α` be a continuously
  differentiable tangent angle of `r`, so that `r' = (cos α, sin α)`. Then
  `∫₀^{2π} α' = 2π`.

## Proof outline

Write the curve as `z : ℝ → ℂ`, so that `z' = exp (i α)`, and let `L = 2π`. Since `z'` is
`L`-periodic, `α (b + L) - α b` does not depend on `b`; call it `2πk`.

* **Hopf's secant map.** For a base point `b`, the direction of `z t - z s` on the triangle
  `b ≤ s ≤ t ≤ b + L`, extended by `z' s` on the diagonal and by `-z' b` at the corner
  `(b, b + L)`, is continuous; it is parametrized by the unit square and lifted to an angle by the
  homotopy lifting property of `Circle.exp`. Along the diagonal the lift is `α`. The two other
  edges carry antipodal directions, so they turn by the same amount, and that amount is `πk`:
  seen from any point of the curve, the rest of the curve turns by `πk`.
* **Winding numbers off the curve.** For `p` off the curve, let `z t₁` be a point of the curve
  closest to `p`. No point of the curve lies strictly between `p` and `z t₁`, so the directions of
  `z t - p` and `z t - z t₁` are never opposite, and the tangent `z' t₁` is orthogonal to
  `z t₁ - p`. Comparing the two angle functions shows that the angle of `z t - p` turns by
  `πk ± π` over a period. Far from the curve it does not turn at all, so `k = ±1`.
* **Area.** By Fubini's theorem and the identity `∫_{|p| < R} (x - p)⁻¹ dp = π x̄` for `|x| < R`
  (computed in polar coordinates with circle integrals), the integral over a disc containing the
  curve of the turning of the angle of `z t - p` is `π ∫₀^L Im (z̄ z') = 2π · signedArea`. The
  curve has measure zero, so if `k = -1` the turning `-π ± π` is nonpositive almost everywhere
  and the signed area is nonpositive. Hence `k = 1`, and `∫₀^L α' = α L - α 0 = 2π`.

The orientation argument avoids the Jordan curve theorem: simplicity enters only through the
secant map and the closest-point comparison.

The secant map and the winding numbers off the curve are
`MathlibExt.Geometry.RotationIndex.IsSimpleClosedCurve.sweep_eq` and
`MathlibExt.Geometry.RotationIndex.IsSimpleClosedCurve.sweep_eq_zero_of_far`, stated there for
curves of any nonzero speed.

## Implementation notes

The definitions and the statement keep the full names they had in the former wanted module, so
the namespace still reads `HopfUmlaufsatzWanted` and repeats `Geometry`; the `dupNamespace`
linter is turned off for these declarations only.

## References

* H. Hopf, *Über die Drehung der Tangenten und Sehnen ebener Kurven*, Compositio Math. 2 (1935).
  Listed as §170 in O. Knill, *Some Fundamental Theorems in Mathematics*. This is the source cited
  by problem `hopf_umlaufsatz` of the lean-eval benchmark (leanprover/lean-eval), from which the
  definitions and the statement are taken.
-/

@[expose] public section

namespace MathlibExt.Geometry.HopfUmlaufsatzWanted
namespace Geometry.HopfUmlaufsatz

set_option linter.dupNamespace false in
/-- **Euclidean plane for the Umlaufsatz.** The Euclidean plane is the space $\mathbb{R}^2$ of
pairs of real numbers with the Euclidean inner product and norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

set_option linter.dupNamespace false in
/-- **Parameter period for the Umlaufsatz.** The parameter period of the closed curves in the
Hopf Umlaufsatz is the real number $2\pi$. -/
noncomputable def period : ℝ := 2 * Real.pi

set_option linter.dupNamespace false in
/-- **Velocity of a plane curve.** For a curve $r : \mathbb{R} \to \mathbb{R}^2$ in the Euclidean
plane and $t \in \mathbb{R}$, the velocity of $r$ at $t$ is its derivative $r'(t) \in \mathbb{R}^2$,
taken to be $0$ where $r$ is not differentiable. -/
noncomputable def velocity (r : ℝ → Plane) (t : ℝ) : Plane := deriv r t

set_option linter.dupNamespace false in
/-- **Planar determinant for the Umlaufsatz.** For vectors $u = (u_0, u_1)$ and
$v = (v_0, v_1)$ in the Euclidean plane $\mathbb{R}^2$, $\det(u, v) = u_0 v_1 - u_1 v_0$, the
signed area of the parallelogram spanned by $u$ and $v$. -/
def det2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

set_option linter.dupNamespace false in
/-- **Signed area of a closed plane curve.** For a curve $r : \mathbb{R} \to \mathbb{R}^2$, the
signed area is $\frac{1}{2}\int_0^{2\pi} \det(r(t), r'(t))\,dt$, where $r'$ is the velocity of
$r$ and $\det(u, v) = u_0 v_1 - u_1 v_0$ (Green's normalization). Its sign fixes the orientation
convention. -/
noncomputable def signedArea (r : ℝ → Plane) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..period, det2 (r t) (velocity r t)

set_option linter.dupNamespace false in
/-- **Positively oriented simple closed unit-speed curve.** A curve
$r : \mathbb{R} \to \mathbb{R}^2$ in the Euclidean plane is a positively oriented simple closed
unit-speed curve when it is continuously differentiable, periodic with period $2\pi$, injective on
$[0, 2\pi)$, has velocity of norm $\lVert r'(t) \rVert = 1$ for every $t \in \mathbb{R}$, and has
positive signed area $\frac{1}{2}\int_0^{2\pi} \det(r(t), r'(t))\,dt > 0$, where
$\det(u, v) = u_0 v_1 - u_1 v_0$. -/
structure IsPositiveSimpleClosedUnitSpeedCurve (r : ℝ → Plane) : Prop where
  smooth : ContDiff ℝ 1 r
  periodic : Function.Periodic r period
  injective_on_period : Set.InjOn r (Set.Ico (0 : ℝ) period)
  unit_speed : ∀ t : ℝ, ‖velocity r t‖ = 1
  positive_orientation : 0 < signedArea r

set_option linter.dupNamespace false in
/-- **Tangent-angle lift.** For a curve $r : \mathbb{R} \to \mathbb{R}^2$ in the Euclidean plane,
a function $\alpha : \mathbb{R} \to \mathbb{R}$ is a tangent-angle lift of $r$ when $\alpha$ is
continuously differentiable and the velocity of $r$ satisfies
$r'(t) = (\cos \alpha(t), \sin \alpha(t))$ for every $t \in \mathbb{R}$. -/
structure IsTangentAngleLift (r : ℝ → Plane) (α : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 α
  velocity_eq : ∀ t : ℝ,
    velocity r t = !₂[Real.cos (α t), Real.sin (α t)]

set_option linter.dupNamespace false in
/-- **Signed curvature.** For a function $\alpha : \mathbb{R} \to \mathbb{R}$ and
$t \in \mathbb{R}$, the signed curvature of $\alpha$ at $t$ is the derivative $\alpha'(t)$, taken
to be $0$ where $\alpha$ is not differentiable at $t$.

When $\alpha$ is a tangent-angle lift of a unit-speed plane curve, this is the signed curvature
of the curve at $t$. -/
noncomputable def signedCurvature (α : ℝ → ℝ) (t : ℝ) : ℝ := deriv α t

set_option linter.dupNamespace false in
/-- **Total signed curvature of a tangent-angle lift.** For a function
$\alpha : \mathbb{R} \to \mathbb{R}$, the total signed curvature is $\int_0^{2\pi} \alpha'(t)\,dt$,
the integral of the signed curvature $\alpha'$ over one parameter period $[0, 2\pi]$. -/
noncomputable def totalCurvature (α : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..period, signedCurvature α t

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

section Proof

/-! ### The area formula -/

/-- The integral of `(x - w)⁻¹` over the circle `|w| = ρ` with respect to the angle. -/
private theorem ring_integral {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρx : ρ ≠ ‖x‖) :
    ∫ φ in (0 : ℝ)..(2 * π), (x - circleMap 0 ρ φ)⁻¹ = if ρ < ‖x‖ then 2 * π / x else 0 := by
  have hne : ∀ φ, circleMap 0 ρ φ ≠ 0 := fun φ => circleMap_ne_center hρ.ne'
  have h1 : ∫ φ in (0 : ℝ)..(2 * π), (x - circleMap 0 ρ φ)⁻¹ =
      ∮ w in C(0, ρ), (I * w)⁻¹ * (x - w)⁻¹ := by
    rw [circleIntegral]
    congr 1; ext φ
    rw [deriv_circleMap, smul_eq_mul, ← mul_assoc,
      show circleMap 0 ρ φ * I * (I * circleMap 0 ρ φ)⁻¹ = 1 by
        rw [mul_comm (circleMap 0 ρ φ) I]; exact mul_inv_cancel₀ (mul_ne_zero I_ne_zero (hne φ)),
      one_mul]
  rw [h1]
  have hsph : ∀ w ∈ sphere (0 : ℂ) ρ, w ≠ 0 ∧ w ≠ x := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨fun h => by rw [h, norm_zero] at hw; exact hρ.ne' hw.symm, fun h => ?_⟩
    rw [h] at hw; exact hρx hw.symm
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero, ite_eq_right_iff.2 (fun h => absurd h (not_lt.2 hρ.le))]
    have : EqOn (fun w : ℂ => (I * w)⁻¹ * (0 - w)⁻¹) (fun w => I • (w - 0) ^ (-2 : ℤ))
        (sphere (0 : ℂ) ρ) := by
      intro w hw
      have hw0 := (hsph w hw).1
      simp only [zero_sub, sub_zero, smul_eq_mul, zpow_neg, zpow_two]
      field_simp
      simp [sq]
    rw [circleIntegral.integral_congr hρ.le this, circleIntegral.integral_smul,
      circleIntegral.integral_sub_zpow_of_ne (by norm_num), smul_zero]
  have : EqOn (fun w : ℂ => (I * w)⁻¹ * (x - w)⁻¹)
      (fun w => (I * x)⁻¹ • ((w - 0)⁻¹ - (w - x)⁻¹)) (sphere (0 : ℂ) ρ) := by
    intro w hw
    obtain ⟨hw0, hwx⟩ := hsph w hw
    have h1 : x - w ≠ 0 := sub_ne_zero.2 (Ne.symm hwx)
    have h2 : w - x ≠ 0 := sub_ne_zero.2 hwx
    simp only [sub_zero, smul_eq_mul]
    field_simp
    ring
  have hint0 : CircleIntegrable (fun w : ℂ => (w - 0)⁻¹) 0 ρ :=
    ContinuousOn.circleIntegrable hρ.le (continuousOn_id.sub continuousOn_const |>.inv₀
      fun w hw => by simpa using (hsph w hw).1)
  have hintx : CircleIntegrable (fun w : ℂ => (w - x)⁻¹) 0 ρ :=
    ContinuousOn.circleIntegrable hρ.le (continuousOn_id.sub continuousOn_const |>.inv₀
      fun w hw => sub_ne_zero.2 (hsph w hw).2)
  rw [circleIntegral.integral_congr hρ.le this, circleIntegral.integral_smul,
    circleIntegral.integral_sub hint0 hintx,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hρ)]
  split_ifs with hlt
  · have : ∮ w in C(0, ρ), (w - x)⁻¹ = 0 := by
      refine circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le countable_empty ?_ ?_
      · refine (continuousOn_id.sub continuousOn_const).inv₀ fun w hw => sub_ne_zero.2 ?_
        intro hwx
        simp only [id, mem_closedBall_zero_iff] at hwx hw
        rw [hwx] at hw
        linarith
      · intro w hw
        refine ((differentiableAt_id.sub (differentiableAt_const _)).inv (sub_ne_zero.2 ?_))
        intro hwx
        rw [sdiff_empty, mem_ball_zero_iff, hwx] at hw
        linarith
    rw [this, sub_zero, smul_eq_mul]
    field_simp
  · have hxb : x ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hρx)
    rw [circleIntegral.integral_sub_inv_of_mem_ball hxb, sub_self, smul_zero]

/-- `‖q‖⁻¹`, cut off outside the ball of radius `r`, is integrable on `ℂ`. -/
private theorem integrable_inv_norm_indicator (r : ℝ) :
    Integrable (fun q : ℂ => (ball (0 : ℂ) r).indicator (fun q => ‖q‖⁻¹) q) := by
  have e : (fun q : ℂ => (ball (0 : ℂ) r).indicator (fun q => ‖q‖⁻¹) q) =
      fun q => (Iio r).indicator (fun y : ℝ => y⁻¹) ‖q‖ := by
    ext q
    by_cases hq : ‖q‖ < r
    · rw [indicator_of_mem (mem_ball_zero_iff.2 hq), indicator_of_mem (show ‖q‖ ∈ Iio r from hq)]
    · rw [indicator_of_notMem (by rwa [mem_ball_zero_iff]),
        indicator_of_notMem (show ‖q‖ ∉ Iio r from hq)]
  rw [e, integrable_fun_norm_addHaar volume, Complex.finrank_real_complex]
  have : EqOn (fun y : ℝ => y ^ (2 - 1) • (Iio r).indicator (fun y : ℝ => y⁻¹) y)
      ((Iio r).indicator (fun _ => (1 : ℝ))) (Ioi 0) := by
    intro y hy
    simp only [smul_eq_mul]
    by_cases hyr : y < r
    · rw [indicator_of_mem hyr, indicator_of_mem hyr]
      simp [(mem_Ioi.1 hy).ne']
    · rw [indicator_of_notMem hyr, indicator_of_notMem hyr, mul_zero]
  refine IntegrableOn.congr_fun ?_ this.symm measurableSet_Ioi
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio]
  have hsub : Iio r ∩ Ioi 0 ⊆ Ioc 0 r := fun y hy => ⟨hy.2, le_of_lt hy.1⟩
  exact integrableOn_const ((measure_mono hsub).trans_lt measure_Ioc_lt_top).ne (by simp)

private theorem integrableOn_inv_norm_sub {x : ℂ} {R : ℝ} (hx : ‖x‖ < R) :
    IntegrableOn (fun p : ℂ => ‖x - p‖⁻¹) (ball (0 : ℂ) R) := by
  have hG := (integrable_inv_norm_indicator (2 * R)).comp_sub_right x
  refine hG.integrableOn.congr_fun (fun p hp => ?_) measurableSet_ball
  simp only
  rw [indicator_of_mem, norm_sub_rev]
  rw [mem_ball_zero_iff] at hp ⊢
  calc ‖p - x‖ ≤ ‖p‖ + ‖x‖ := norm_sub_le _ _
    _ < 2 * R := by linarith

private theorem setIntegral_inv_norm_sub_le {x : ℂ} {R : ℝ} (hx : ‖x‖ < R) :
    ∫ p in ball (0 : ℂ) R, ‖x - p‖⁻¹ ≤
      ∫ q : ℂ, (ball (0 : ℂ) (2 * R)).indicator (fun q => ‖q‖⁻¹) q := by
  have hG := (integrable_inv_norm_indicator (2 * R)).comp_sub_right x
  calc ∫ p in ball (0 : ℂ) R, ‖x - p‖⁻¹
        = ∫ p in ball (0 : ℂ) R, (ball (0 : ℂ) (2 * R)).indicator (fun q => ‖q‖⁻¹) (p - x) := by
          refine setIntegral_congr_fun measurableSet_ball fun p hp => ?_
          rw [indicator_of_mem, norm_sub_rev]
          rw [mem_ball_zero_iff] at hp ⊢
          calc ‖p - x‖ ≤ ‖p‖ + ‖x‖ := norm_sub_le _ _
            _ < 2 * R := by linarith
    _ ≤ ∫ p, (ball (0 : ℂ) (2 * R)).indicator (fun q => ‖q‖⁻¹) (p - x) :=
          setIntegral_le_integral hG (Eventually.of_forall fun p =>
            indicator_nonneg (fun q _ => inv_nonneg.2 (norm_nonneg q)) _)
    _ = _ := integral_sub_right_eq_self (fun q => (ball (0 : ℂ) (2 * R)).indicator
          (fun q => ‖q‖⁻¹) q) x

private theorem integrableOn_inv_sub {x : ℂ} {R : ℝ} (hx : ‖x‖ < R) :
    IntegrableOn (fun p : ℂ => (x - p)⁻¹) (ball (0 : ℂ) R) :=
  Integrable.mono' (integrableOn_inv_norm_sub hx)
    (measurable_const.sub measurable_id).inv.aestronglyMeasurable
    (Eventually.of_forall fun p => by simp [norm_inv])

/-- **The integral of `(x - p)⁻¹` over a disc.** For `‖x‖ < R`,
`∫_{|p| < R} (x - p)⁻¹ dp = π x̄`: in polar coordinates, the circles of radius `ρ < ‖x‖`
contribute `2πρ / x` each and the larger ones nothing. -/
private theorem integral_ball_inv_sub {x : ℂ} {R : ℝ} (hx : ‖x‖ < R) :
    ∫ p in ball (0 : ℂ) R, (x - p)⁻¹ = π * conj x := by
  set f : ℂ → ℂ := (ball (0 : ℂ) R).indicator (fun p => (x - p)⁻¹) with hf
  have hfi : Integrable f := by
    rw [hf, integrable_indicator_iff measurableSet_ball]
    exact integrableOn_inv_sub hx
  have hfm : Measurable f :=
    (measurable_const.sub measurable_id).inv.indicator measurableSet_ball
  have hsymm : ∀ q : ℝ × ℝ, Complex.polarCoord.symm q = circleMap 0 q.1 q.2 := by
    intro q
    rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]
    push_cast; ring
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target]
  set g : ℝ × ℝ → ℂ := fun q => q.1 • f (Complex.polarCoord.symm q) with hg
  have hsymm_cont : Continuous (fun q : ℝ × ℝ => Complex.polarCoord.symm q) := by
    have : (fun q : ℝ × ℝ => Complex.polarCoord.symm q) =
        fun q => (q.1 : ℂ) * (Real.cos q.2 + Real.sin q.2 * I) := by
      funext q; exact Complex.polarCoord_symm_apply q
    rw [this]; fun_prop
  have hgm : Measurable g := measurable_fst.smul (hfm.comp hsymm_cont.measurable)
  have hgi : IntegrableOn g (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume) := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    have : ∫⁻ q in Ioi 0 ×ˢ Ioo (-π) π, ‖g q‖ₑ ∂(volume.prod volume) = ∫⁻ p, ‖f p‖ₑ := by
      rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, ← Measure.volume_eq_prod]
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_
      simp only [g, eNorm_smul, smul_eq_mul]
      rw [Real.eNorm_of_nonneg (le_of_lt hq.1)]
    rw [HasFiniteIntegral, this]
    exact hfi.2
  have hinner : ∀ ρ ∈ Ioi (0 : ℝ), ρ ≠ ‖x‖ →
      ∫ φ in Ioo (-π) π, g (ρ, φ) = (Iio ‖x‖).indicator (fun ρ => ρ • (2 * π / x)) ρ := by
    intro ρ hρ hρx
    have hρ' : 0 < ρ := hρ
    have hcm : ∀ φ, ‖circleMap 0 ρ φ‖ = ρ := fun φ => by
      rw [norm_circleMap_zero, abs_of_pos hρ']
    simp only [g, hsymm]
    by_cases hρR : ρ < R
    · have hfe : ∀ φ, f (circleMap 0 ρ φ) = (x - circleMap 0 ρ φ)⁻¹ := fun φ =>
        indicator_of_mem (mem_ball_zero_iff.2 (by rw [hcm]; exact hρR)) _
      simp only [hfe]
      rw [integral_smul]
      have hring : ∫ φ in Ioo (-π) π, (x - circleMap 0 ρ φ)⁻¹ =
          if ρ < ‖x‖ then 2 * π / x else 0 := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        have hper : Function.Periodic (fun φ => (x - circleMap 0 ρ φ)⁻¹) (2 * π) := fun φ => by
          simp only [periodic_circleMap 0 ρ φ]
        have := hper.intervalIntegral_add_eq (-π) 0
        rw [show -π + 2 * π = π by ring, zero_add] at this
        rw [this]
        exact ring_integral hρ' hρx
      rw [hring]
      by_cases h : ρ < ‖x‖
      · rw [ite_eq_left_iff.2 (fun h' => absurd h h'), indicator_of_mem (show ρ ∈ Iio ‖x‖ from h)]
      · rw [ite_eq_right_iff.2 (fun h' => absurd h' h),
          indicator_of_notMem (show ρ ∉ Iio ‖x‖ from h), smul_zero]
    · have hfe : ∀ φ, f (circleMap 0 ρ φ) = 0 := fun φ =>
        indicator_of_notMem (by rw [mem_ball_zero_iff, hcm]; exact hρR) _
      simp only [hfe, smul_zero, integral_zero]
      rw [indicator_of_notMem]
      simp only [mem_Iio, not_lt]
      linarith [not_lt.1 hρR]
  have hnull : ∀ᵐ ρ ∂(volume : Measure ℝ), ρ ≠ ‖x‖ := by
    rw [ae_iff]; simp
  rw [Measure.volume_eq_prod, setIntegral_prod g hgi,
    setIntegral_congr_ae measurableSet_Ioi (g := (Iio ‖x‖).indicator (fun ρ => ρ • (2 * π / x)))
      (by filter_upwards [hnull] with ρ hρx hρ using hinner ρ hρ hρx),
    setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_smul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (norm_nonneg x), integral_id]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have h1 : (x : ℂ) * conj x = ((‖x‖ : ℝ) : ℂ) ^ 2 := Complex.mul_conj' x
    rw [Complex.real_smul]
    push_cast
    field_simp
    linear_combination -h1

/-- **Area formula for the winding sweep.** For a unit-speed `C¹` curve inside the disc of
radius `R`, the integral over the disc of the total angle change of `z t - p` is `π` times the
integral of `Im (z̄ z')`. -/
private theorem integral_ball_sweep {z : ℝ → ℂ} {L R : ℝ} (hL : 0 ≤ L) (hz : Continuous z)
    (hz' : Continuous (deriv z)) (hnorm : ∀ t, ‖deriv z t‖ = 1) (hR : ∀ t, ‖z t‖ < R) :
    ∫ p in ball (0 : ℂ) R, (∫ t in (0 : ℝ)..L, deriv z t / (z t - p)).im =
      π * ∫ t in (0 : ℝ)..L, (conj (z t) * deriv z t).im := by
  set μ : Measure ℂ := volume.restrict (ball (0 : ℂ) R) with hμ
  set ν : Measure ℝ := volume.restrict (Ioc 0 L) with hν
  set F : ℂ × ℝ → ℂ := fun q => deriv z q.2 / (z q.2 - q.1) with hF
  have hFm : Measurable F :=
    (hz'.measurable.comp measurable_snd).div
      ((hz.measurable.comp measurable_snd).sub measurable_fst)
  set C := ∫ q : ℂ, (ball (0 : ℂ) (2 * R)).indicator (fun q => ‖q‖⁻¹) q
  have hFi : Integrable F (μ.prod ν) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun t => ?_
      simp only [F, div_eq_mul_inv]
      exact (integrableOn_inv_sub (hR t)).const_mul (deriv z t)
    · refine Integrable.mono' (integrable_const C) ?_ (Eventually.of_forall fun t => ?_)
      · exact (hFm.norm.aestronglyMeasurable.prod_swap (μ := ν) (ν := μ)).integral_prod_right'
      · rw [Real.norm_of_nonneg (integral_nonneg fun p => norm_nonneg _)]
        have : ∫ p, ‖F (p, t)‖ ∂μ = ∫ p in ball (0 : ℂ) R, ‖z t - p‖⁻¹ := by
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          simp [F, hnorm]
        rw [this]
        exact setIntegral_inv_norm_sub_le (hR t)
  have hswap := integral_integral_swap (f := fun p t => F (p, t)) hFi
  have hint_p : Integrable (fun p => ∫ t, F (p, t) ∂ν) μ := hFi.integral_prod_left
  have hL1 : ∫ p in ball (0 : ℂ) R, (∫ t in (0 : ℝ)..L, deriv z t / (z t - p)).im =
      (∫ p, ∫ t, F (p, t) ∂ν ∂μ).im := by
    rw [← RCLike.im_to_complex, ← integral_im hint_p]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [intervalIntegral.integral_of_le hL, F, RCLike.im_to_complex, hν]
  have hR1 : ∫ t, ∫ p, F (p, t) ∂μ ∂ν = ∫ t, (π : ℂ) * (conj (z t) * deriv z t) ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [F, div_eq_mul_inv]
    rw [integral_const_mul, integral_ball_inv_sub (hR t)]
    ring
  have hcont : Continuous fun t => conj (z t) * deriv z t :=
    (Complex.continuous_conj.comp hz).mul hz'
  rw [hL1, hswap, hR1, integral_const_mul, Complex.im_ofReal_mul,
    intervalIntegral.integral_of_le hL, ← RCLike.im_to_complex, ← integral_im
      (hcont.integrableOn_Ioc (μ := volume))]
  simp only [RCLike.im_to_complex]

/-- The image of a differentiable curve has measure zero in `ℂ`. -/
private theorem volume_range_eq_zero {z : ℝ → ℂ} (hz : Differentiable ℝ z) :
    volume (range z) = 0 := by
  set F : ℂ → ℂ := fun w => z w.re
  have hF : DifferentiableOn ℝ F (LinearMap.ker Complex.imLm : Set ℂ) :=
    (hz.comp Complex.reCLM.differentiable).differentiableOn
  have hs : volume (LinearMap.ker Complex.imLm : Set ℂ) = 0 := by
    refine Measure.addHaar_submodule volume _ fun h => ?_
    have : I ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
    simp at this
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hF hs)
  rintro _ ⟨t, rfl⟩
  exact ⟨(t : ℂ), by simp, by simp [F]⟩

end Proof

/- **Hopf Umlaufsatz.** A positively oriented simple closed unit-speed plane
curve has total signed curvature `2π`. -/
set_option linter.dupNamespace false in
/-- **Hopf's Umlaufsatz.** Let $r : \mathbb{R} \to \mathbb{R}^2$ be a positively oriented simple
closed unit-speed plane curve: $r$ is continuously differentiable and $2\pi$-periodic, injective
on $[0, 2\pi)$, satisfies $\lVert r'(t) \rVert = 1$ for all $t$, and has positive signed area
$\frac{1}{2}\int_0^{2\pi} \det(r(t), r'(t))\,dt > 0$, where $\det(u, v) = u_0 v_1 - u_1 v_0$.
Let $\alpha : \mathbb{R} \to \mathbb{R}$ be a continuously differentiable tangent-angle lift of
$r$, that is, $r'(t) = (\cos \alpha(t), \sin \alpha(t))$ for all $t$. Then the total signed
curvature over one period is $2\pi$: $\int_0^{2\pi} \alpha'(t)\,dt = 2\pi$.

Source: H. Hopf, *Über die Drehung der Tangenten...*, Compositio Math. 2 (1935). Knill, §170.
Via leanprover/lean-eval@38361be, problem `hopf_umlaufsatz`. -/
theorem hopf_umlaufsatz
    {r : ℝ → Plane} {α : ℝ → ℝ}
    (_hr : IsPositiveSimpleClosedUnitSpeedCurve r)
    (_hα : IsTangentAngleLift r α) :
    totalCurvature α = 2 * Real.pi := by
  set e : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm with he
  have he_apply : ∀ v : Plane, e v = (v 0 : ℂ) + (v 1 : ℂ) * I := fun v =>
    Complex.orthonormalBasisOneI_repr_symm_apply v
  set z : ℝ → ℂ := fun t => e (r t) with hz
  set L : ℝ := period with hLdef
  have hL : 0 < L := by simp only [L, period]; positivity
  have hr_diff : Differentiable ℝ r := _hr.smooth.differentiable one_ne_zero
  have hz_deriv : ∀ t, HasDerivAt z (e (deriv r t)) t := fun t =>
    (e.hasFDerivAt (x := r t)).comp_hasDerivAt t (hr_diff t).hasDerivAt
  have hz_deriv_eq : ∀ t, deriv z t = e (deriv r t) := fun t => (hz_deriv t).deriv
  have hz_diff : Differentiable ℝ z := fun t => (hz_deriv t).differentiableAt
  have hz'_cont : Continuous (deriv z) := by
    rw [show deriv z = fun t => e (deriv r t) from funext hz_deriv_eq]
    exact e.continuous.comp (_hr.smooth.continuous_deriv le_rfl)
  have hz_exp : ∀ t, deriv z t = (Circle.exp (α t) : ℂ) := by
    intro t
    rw [hz_deriv_eq, ← velocity, _hα.velocity_eq, he_apply, Circle.coe_exp, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have hnorm : ∀ t, ‖deriv z t‖ = 1 := fun t => by rw [hz_exp]; exact Circle.norm_coe _
  have hC : RotationIndex.IsSimpleClosedCurve z L α :=
    { pos := hL
      diff := hz_diff
      cont_deriv := hz'_cont
      periodic := fun t => by
        change e (r (t + period)) = e (r t)
        rw [_hr.periodic t]
      inj := fun s hs t ht hst => _hr.injective_on_period hs ht (e.injective hst)
      cont := _hα.smooth.continuous
      deriv_ne := fun t h0 => by simpa [h0] using hnorm t
      deriv_eq := fun t => by rw [hnorm t, hz_exp t, Circle.coe_exp]; simp }
  -- the signed area in complex form
  have harea : signedArea r = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..L, (conj (z t) * deriv z t).im := by
    simp only [signedArea, L]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hz_deriv_eq t]
    simp only [hz, he_apply, det2, velocity]
    simp
    ring
  -- a radius containing the curve
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hz_diff.continuous.continuousOn
  have hbound : ∀ t, ‖z t‖ ≤ M := by
    intro t
    obtain ⟨s, hs, hzs⟩ := hC.periodic.exists_mem_Ico₀ hL t
    rw [hzs]
    exact hM s (Ico_subset_Icc_self hs)
  set R := |M| + 1 with hR
  have hzR : ∀ t, ‖z t‖ < R := fun t => by
    have := hbound t; have := le_abs_self M; linarith
  have hR0 : 0 < R := by positivity
  -- the far point fixes the rotation index up to sign
  have hfar : ∀ t, ‖z t‖ < ‖(R : ℂ)‖ := fun t => by
    rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]; exact hzR t
  have hzero := hC.sweep_eq_zero_of_far hfar
  have hp₀ : ∀ t, z t ≠ (R : ℂ) := fun t h => by
    have := hfar t; rw [h] at this; exact lt_irrefl _ this
  obtain ⟨σ₀, hσ₀, hsw₀⟩ := hC.sweep_eq hp₀
  rw [hzero] at hsw₀
  have hrot : α L - α 0 = 2 * π := by
    rcases hσ₀ with rfl | rfl
    · -- rotation index `-1`: the signed area would be nonpositive
      exfalso
      have hle : ∀ p : ℂ, p ∉ range z →
          (∫ t in (0 : ℝ)..L, deriv z t / (z t - p)).im ≤ 0 := by
        intro p hp
        have hp' : ∀ t, z t ≠ p := fun t h => hp ⟨t, h⟩
        obtain ⟨σ, hσ, hsw⟩ := hC.sweep_eq hp'
        rcases hσ with rfl | rfl <;> linarith [Real.pi_pos]
      have hae : ∀ᵐ p ∂(volume : Measure ℂ),
          (∫ t in (0 : ℝ)..L, deriv z t / (z t - p)).im ≤ 0 := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_range_eq_zero hz_diff)] with p hp
        exact hle p hp
      have hint := integral_ball_sweep hL.le hz_diff.continuous hz'_cont hnorm hzR
      have hnp : ∫ p in ball (0 : ℂ) R, (∫ t in (0 : ℝ)..L, deriv z t / (z t - p)).im ≤ 0 :=
        setIntegral_nonpos_of_ae hae
      rw [hint] at hnp
      have hpos := _hr.positive_orientation
      rw [harea] at hpos
      have : ∫ t in (0 : ℝ)..L, (conj (z t) * deriv z t).im ≤ 0 := by
        by_contra h
        push Not at h
        have := mul_pos Real.pi_pos h
        linarith
      linarith
    · linarith
  -- conclude with the fundamental theorem of calculus
  have hα_diff : Differentiable ℝ α := _hα.smooth.differentiable one_ne_zero
  have hα'_cont : Continuous (deriv α) := _hα.smooth.continuous_deriv le_rfl
  simp only [totalCurvature, signedCurvature]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hα_diff t).hasDerivAt)
    (hα'_cont.intervalIntegrable _ _)]
  exact hrot

end Geometry.HopfUmlaufsatz

end MathlibExt.Geometry.HopfUmlaufsatzWanted
