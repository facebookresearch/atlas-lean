/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Non-quadratic entire solutions of `u₁₁u₂₂ = 1`

There is a smooth non-quadratic solution on all of `ℝ²` with both pure second derivatives
positive. Following Mooney and Savin, take the separated product `u(x₁, x₂) = f(x₁) f(x₂)`.
To solve `f f'' = 1`, use the inverse `g` of the primitive of `s ↦ exp (s² / 2)` vanishing
at zero, and take `f(x) = exp (g(x)² / 2)`. The inverse is defined and smooth on all of `ℝ`
since the primitive has derivative at least one. The horizontal second derivative of `u`
is not constant, so `u` is not quadratic. In the published article, Corollary 1 rules out
a global quadratic bound for any non-quadratic entire solution in the elliptic branch.
The rate $|x|^2 \log |x|$ along the diagonals is specific to the construction in §4,
not a claim of the corollary or of the Lean theorem.

## References

* Connor Mooney and Ovidiu Savin, *Regularity results for the equation $u_{11}u_{22} = 1$*,
  Discrete and Continuous Dynamical Systems 39 (2019), no. 12, pp. 6865–6876,
  Theorem 1.3 and §4, https://doi.org/10.3934/dcds.2019235.
* Xiangwen Zhang, Problem 1.45 in *AimPL: Nonlinear PDEs in real and complex geometry*,
  §1 (Monge-Ampère equations), https://aimpl.org/nonlinpdegeom/1/.

Source: AimPL: Nonlinear PDEs in real and complex geometry, Section 1 (Monge-Ampère equations),
https://aimpl.org/nonlinpdegeom/1/, Problem 1.45 (Xiangwen Zhang). UnsolvedMath record UM-20002421
(`AIM-PDES-0033`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

open Filter
open scoped ContDiff Topology

namespace MathlibExt.Analysis.NonQuadraticEntireU11U22AIMPDEsProblem33Wanted

@[expose] public section

/-- The pure second derivative `u₁₁(x) = ∂²u/∂x₁²` of `u : ℝ × ℝ → ℝ` at `x`: the second
derivative of the horizontal slice `t ↦ u (t, x₂)` at `x₁`. -/
noncomputable def d11 (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  iteratedDeriv 2 (fun t => u (t, x.2)) x.1

/-- The pure second derivative `u₂₂(x) = ∂²u/∂x₂²` of `u : ℝ × ℝ → ℝ` at `x`: the second
derivative of the vertical slice `t ↦ u (x₁, t)` at `x₂`. -/
noncomputable def d22 (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  iteratedDeriv 2 (fun t => u (x.1, t)) x.2

/-- `u` is a quadratic polynomial in the coordinates `(x₁, x₂)`. -/
def IsQuadraticPolynomial (u : ℝ × ℝ → ℝ) : Prop :=
  ∃ a b c d e f : ℝ, ∀ x : ℝ × ℝ,
    u x = a * x.1 ^ 2 + b * x.1 * x.2 + c * x.2 ^ 2 + d * x.1 + e * x.2 + f

/-- AimPL Problem 1.45 with the growth condition removed: every smooth entire solution
`u : ℝ² → ℝ` of `u₁₁ u₂₂ = 1` that is convex along horizontal lines (`u₁₁ > 0`, the elliptic
branch) is a quadratic polynomial. -/
def entireSolutionsQuadratic : Prop :=
  ∀ u : ℝ × ℝ → ℝ, ContDiff ℝ ∞ u → (∀ x, 0 < d11 u x) → (∀ x, d11 u x * d22 u x = 1) →
    IsQuadraticPolynomial u

end

/-- **Horizontal second derivative of a separated product.** Only the first factor is
differentiated. -/
public lemma d11_mul_separated (f g : ℝ → ℝ) (x : ℝ × ℝ) :
    d11 (fun p => f p.1 * g p.2) x = iteratedDeriv 2 f x.1 * g x.2 :=
  iteratedDeriv_mul_const_field f (g x.2)

/-- **Vertical second derivative of a separated product.** Only the second factor is
differentiated. -/
public lemma d22_mul_separated (f g : ℝ → ℝ) (x : ℝ × ℝ) :
    d22 (fun p => f p.1 * g p.2) x = f x.1 * iteratedDeriv 2 g x.2 :=
  iteratedDeriv_const_mul_field (f x.1) g

/-- **Constant horizontal second derivative.** The horizontal pure second derivative of a
quadratic polynomial is the same at every point. -/
public lemma IsQuadraticPolynomial.d11_eq {u : ℝ × ℝ → ℝ} (hu : IsQuadraticPolynomial u)
    (x y : ℝ × ℝ) : d11 u x = d11 u y := by
  obtain ⟨a, b, c, d, e, k, h⟩ := hu
  have hd (p : ℝ × ℝ) : d11 u p = 2 * a := by
    have hs (t : ℝ) : HasDerivAt (fun v => u (v, p.2)) (2 * a * t + (b * p.2 + d)) t := by
      have hp := (((hasDerivAt_pow 2 t).const_mul a).add
        (((hasDerivAt_id t).const_mul b).mul_const p.2)).add_const (c * p.2 ^ 2)
      have hq := ((hp.add ((hasDerivAt_id t).const_mul d)).add_const (e * p.2)).add_const k
      convert hq using 1
      · ext v
        exact h (v, p.2)
      · simp only [Nat.cast_ofNat]
        ring
    have hs' : deriv (fun v => u (v, p.2)) = fun t => 2 * a * t + (b * p.2 + d) :=
      funext fun t => (hs t).deriv
    rw [d11, iteratedDeriv_succ, iteratedDeriv_one, hs']
    simpa only [id_eq, mul_one] using
      ((((hasDerivAt_id p.1).const_mul (2 * a)).add_const (b * p.2 + d))).deriv
  rw [hd x, hd y]

private noncomputable def primitive (s : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..s, Real.exp (v ^ 2 / 2)

private lemma hasStrictDerivAt_primitive (s : ℝ) :
    HasStrictDerivAt primitive (Real.exp (s ^ 2 / 2)) s := by
  have hc : Continuous (fun v : ℝ => Real.exp (v ^ 2 / 2)) := by fun_prop
  exact hc.integral_hasStrictDerivAt 0 s

private lemma primitive_strictMono : StrictMono primitive := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(hasStrictDerivAt_primitive s).hasDerivAt.deriv]
  exact Real.exp_pos _

private lemma primitive_surjective : Function.Surjective primitive := by
  have hmono : Monotone (fun s : ℝ => primitive s - s) := by
    have hs (s : ℝ) : HasDerivAt (fun t => primitive t - t) (Real.exp (s ^ 2 / 2) - 1) s :=
      (hasStrictDerivAt_primitive s).hasDerivAt.sub (hasDerivAt_id s)
    refine monotone_of_deriv_nonneg (fun s => (hs s).differentiableAt) fun s => ?_
    rw [(hs s).deriv]
    exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hzero : primitive 0 = 0 := by simp [primitive]
  intro x
  have hl : primitive (min x 0) ≤ x := by
    have hh := hmono (min_le_right x (0 : ℝ))
    simp only [hzero, sub_zero] at hh
    linarith [min_le_left x (0 : ℝ)]
  have hr : x ≤ primitive (max x 0) := by
    have hh := hmono (le_max_right x (0 : ℝ))
    simp only [hzero, sub_zero] at hh
    linarith [le_max_left x (0 : ℝ)]
  have hc : Continuous primitive :=
    continuous_iff_continuousAt.mpr fun s => (hasStrictDerivAt_primitive s).hasDerivAt.continuousAt
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (le_trans (min_le_right x 0) (le_max_right x 0))
    hc.continuousOn (show x ∈ Set.Icc _ _ from ⟨hl, hr⟩)
  exact ⟨s, hs⟩

private noncomputable def primitiveEquiv : ℝ ≃o ℝ :=
  primitive_strictMono.orderIsoOfSurjective primitive primitive_surjective

private noncomputable def profile (x : ℝ) : ℝ :=
  Real.exp ((primitiveEquiv.symm x) ^ 2 / 2)

private lemma profile_pos (x : ℝ) : 0 < profile x := Real.exp_pos _

private lemma hasDerivAt_primitiveEquiv_symm (x : ℝ) :
    HasDerivAt (⇑primitiveEquiv.symm) (profile x)⁻¹ x := by
  have hi : ∀ᶠ s in 𝓝 (primitiveEquiv.symm x), primitiveEquiv.symm (primitive s) = s :=
    Eventually.of_forall primitiveEquiv.symm_apply_apply
  have hx : primitive (primitiveEquiv.symm x) = x := primitiveEquiv.apply_symm_apply x
  have h := ((hasStrictDerivAt_primitive (primitiveEquiv.symm x)).to_local_left_inverse
    (Real.exp_ne_zero _) hi).hasDerivAt
  rwa [hx] at h

private lemma contDiff_primitiveEquiv_symm : ContDiff ℝ ∞ (⇑primitiveEquiv.symm) := by
  refine primitiveEquiv.toHomeomorph.contDiff_symm_deriv (fun x => Real.exp_ne_zero (x ^ 2 / 2))
    (fun x => (hasStrictDerivAt_primitive x).hasDerivAt) ?_
  change ContDiff ℝ ∞ primitive
  refine contDiff_infty_iff_deriv.mpr ⟨fun x =>
    (hasStrictDerivAt_primitive x).hasDerivAt.differentiableAt, ?_⟩
  rw [show deriv primitive = (fun s => Real.exp (s ^ 2 / 2)) from
    funext fun x => (hasStrictDerivAt_primitive x).hasDerivAt.deriv]
  fun_prop

private lemma contDiff_profile : ContDiff ℝ ∞ profile :=
  ((contDiff_primitiveEquiv_symm.pow 2).div_const 2).exp

private lemma hasDerivAt_profile (x : ℝ) : HasDerivAt profile (primitiveEquiv.symm x) x := by
  have h := (((hasDerivAt_primitiveEquiv_symm x).pow 2).div_const 2).exp
  convert h using 1
  · rfl
  · change _ = profile x * (2 * primitiveEquiv.symm x ^ (2 - 1 : ℕ) * (profile x)⁻¹ / 2)
    rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one]
    field_simp [(profile_pos x).ne']

private lemma iteratedDeriv_two_profile (x : ℝ) : iteratedDeriv 2 profile x = (profile x)⁻¹ := by
  have hp : deriv profile = ⇑primitiveEquiv.symm := funext fun x => (hasDerivAt_profile x).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hp, (hasDerivAt_primitiveEquiv_symm x).deriv]

private lemma primitiveEquiv_symm_zero : primitiveEquiv.symm 0 = 0 := by
  apply primitiveEquiv.injective
  rw [primitiveEquiv.apply_symm_apply]
  simp [primitiveEquiv, primitive]

private lemma profile_zero : profile 0 = 1 := by
  simp [profile, primitiveEquiv_symm_zero]

private lemma one_lt_profile_one : 1 < profile 1 := by
  have hn : primitiveEquiv.symm 1 ≠ 0 := by
    rw [← primitiveEquiv_symm_zero]
    exact fun h => one_ne_zero (primitiveEquiv.symm.injective h)
  calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ < profile 1 := Real.exp_lt_exp.mpr (div_pos (sq_pos_of_ne_zero hn) (by norm_num))

/-- **Non-quadratic entire solution.** There is a smooth, coordinate-convex, non-quadratic
entire solution of `u₁₁u₂₂ = 1`; hence the growth condition in AimPL Problem 1.45 cannot be
removed.

Sources: AimPL: Nonlinear PDEs in real and complex geometry, §1, Problem 1.45 (Xiangwen Zhang),
https://aimpl.org/nonlinpdegeom/1/; C. Mooney and O. Savin, *Regularity results for the equation
u11u22 = 1*, Discrete Contin. Dyn. Syst. 39 (2019), no. 12, Theorem 1.3 and §4 for the construction,
https://doi.org/10.3934/dcds.2019235. -/
public theorem entireSolutionsQuadratic_refuted : ¬ entireSolutionsQuadratic := by
  let u : ℝ × ℝ → ℝ := fun x => profile x.1 * profile x.2
  have hs : ContDiff ℝ ∞ u :=
    (contDiff_profile.comp contDiff_fst).mul (contDiff_profile.comp contDiff_snd)
  have h11 (x : ℝ × ℝ) : d11 u x = (profile x.1)⁻¹ * profile x.2 := by
    dsimp only [u]
    rw [d11_mul_separated, iteratedDeriv_two_profile]
  have h22 (x : ℝ × ℝ) : d22 u x = profile x.1 * (profile x.2)⁻¹ := by
    dsimp only [u]
    rw [d22_mul_separated, iteratedDeriv_two_profile]
  intro h
  have hq := h u hs (fun x => by
    rw [h11]
    exact mul_pos (inv_pos.mpr (profile_pos _)) (profile_pos _)) (fun x => by
    rw [h11, h22]
    field_simp [(profile_pos x.1).ne', (profile_pos x.2).ne'])
  have hconst := hq.d11_eq (0, 0) (0, 1)
  simp only [h11, profile_zero, inv_one, one_mul] at hconst
  exact (ne_of_gt one_lt_profile_one) hconst.symm

end MathlibExt.Analysis.NonQuadraticEntireU11U22AIMPDEsProblem33Wanted
