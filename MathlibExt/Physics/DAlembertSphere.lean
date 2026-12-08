/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # D'Alembert's paradox for a sphere

For positive radius, speed, and density and arbitrary far-field pressure, the Cartesian
gradient gives smoothness, zero divergence and curl, the steady Euler equations, spherical
and boundary formulas, and far-field limits. Azimuthal integration and inclination
reflection give zero vector pressure force.

Source: D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, §§2.3.2–2.3.3,
Eqs. (2.27)–(2.31), pp. 34–39; Cambridge University Press, Lectures on Theoretical Physics,
Volume 4. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace

namespace MathlibExt.Physics

private lemma norm_derivative (x : Space 3) (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space 3 => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hc : (‖x‖⁻¹ • innerSL ℝ x) =
      (1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x) := by
    ext y
    simp [Real.sqrt_sq (norm_nonneg x), two_smul, smul_eq_mul]
    field_simp
    ring
  rw [← hc] at h
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h

set_option backward.isDefEq.respectTransparency false in
private lemma velocity_formula (R U : ℝ) (x : Space 3) (hx : x ≠ 0) :
    Space.grad (fun y : Space 3 => U * (1 + R ^ 3 / (2 * ‖y‖ ^ 3)) * y 2) x =
      (U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3))) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) -
        (3 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 5)) • Space.basis.repr x := by
  have hn := norm_derivative x hx
  have hz : HasFDerivAt (fun y : Space 3 => y 2) (Space.coordCLM 2) x := by
    convert (Space.coordCLM (2 : Fin 3)).hasFDerivAt (x := x) using 1
    ext y
    simp [Space.coordCLM_apply, Space.coord_apply]
  have hn0 : 2 * ‖x‖ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 (norm_ne_zero_iff.mpr hx))
  have hi := (hasFDerivAt_inv hn0).comp x ((hn.pow 3).const_mul 2)
  have hφ := (((hasFDerivAt_const (1 : ℝ) x).add
    (hi.const_mul (R ^ 3))).const_mul U).mul hz
  simp only [Pi.add_apply, Function.comp_apply] at hφ
  change HasFDerivAt (fun y : Space 3 => U * (1 + R ^ 3 * (2 * ‖y‖ ^ 3)⁻¹) * y 2) _ x at hφ
  ext i
  simp only [div_eq_mul_inv]
  rw [Space.grad_apply, Space.deriv_eq_fderiv_basis, hφ.fderiv]
  simp [Space.basis_repr_apply, Space.coordCLM_apply, Space.coord_apply,
    Space.basis_apply, smul_eq_mul,
    PiLp.sub_apply, PiLp.smul_apply]
  field_simp
  ring

private noncomputable def flowVelocity (R U : ℝ) (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  (U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3))) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) -
    (3 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 5)) • Space.basis.repr x

set_option backward.isDefEq.respectTransparency false in
private lemma flow_derivative (R U : ℝ) (x y : Space 3) (hx : x ≠ 0) (i : Fin 3) :
    (fderiv ℝ (flowVelocity R U) x y) i =
      -(3 * U * R ^ 3 / (2 * ‖x‖ ^ 5)) *
        (x i * y 2 + x 2 * y i + (if i = 2 then ⟪x, y⟫_ℝ else 0)) +
      (15 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 7)) * ⟪x, y⟫_ℝ * x i := by
  have hn := norm_derivative x hx
  have hn0 := norm_ne_zero_iff.mpr hx
  have hz : HasFDerivAt (fun y : Space 3 => y 2) (Space.coordCLM 2) x := by
    convert (Space.coordCLM (2 : Fin 3)).hasFDerivAt (x := x) using 1
    ext y
    simp [Space.coordCLM_apply, Space.coord_apply]
  have h3 := (hasFDerivAt_inv (mul_ne_zero (by norm_num) (pow_ne_zero 3 hn0))).comp x
    ((hn.pow 3).const_mul 2)
  have h5 := (hasFDerivAt_inv (mul_ne_zero (by norm_num) (pow_ne_zero 5 hn0))).comp x
    ((hn.pow 5).const_mul 2)
  have hA := ((hasFDerivAt_const (1 : ℝ) x).add (h3.const_mul (R ^ 3))).const_mul U
  have hB := (hz.const_mul (3 * U * R ^ 3)).mul h5
  have hrepr : HasFDerivAt (Space.basis.repr : Space 3 → EuclideanSpace ℝ (Fin 3))
      Space.basis.repr.toContinuousLinearMap x :=
    Space.basis.repr.toContinuousLinearMap.hasFDerivAt
  have hV := (hA.smul_const (𝕜' := ℝ) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).sub
    (hB.smul (𝕜' := ℝ) hrepr)
  change HasFDerivAt (𝕜 := ℝ) (fun q : Space 3 =>
    (U * (1 + R ^ 3 * (2 * ‖q‖ ^ 3)⁻¹)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) -
      (3 * U * R ^ 3 * q 2 * (2 * ‖q‖ ^ 5)⁻¹) • Space.basis.repr q) _ x at hV
  change (fderiv ℝ (fun q : Space 3 =>
    (U * (1 + R ^ 3 / (2 * ‖q‖ ^ 3))) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) -
      (3 * U * R ^ 3 * q 2 / (2 * ‖q‖ ^ 5)) • Space.basis.repr q) x y) i = _
  simp only [div_eq_mul_inv]
  rw [hV.fderiv]
  simp [Space.coordCLM_apply, Space.coord_apply, Space.basis_repr_apply,
    smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply]
  split_ifs <;> field_simp <;> ring


private lemma flow_smooth (R U : ℝ) (x : Space 3) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (flowVelocity R U) x := by
  have hn : ContDiffAt ℝ ∞ (fun q : Space 3 => ‖q‖) x := contDiffAt_norm ℝ hx
  unfold flowVelocity
  fun_prop (discharger := simp [hx])

private lemma velocity_eventually (R U : ℝ) (x : Space 3) (hx : x ≠ 0) :
    Space.grad (fun y : Space 3 => U * (1 + R ^ 3 / (2 * ‖y‖ ^ 3)) * y 2)
      =ᶠ[𝓝 x] flowVelocity R U := by
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact velocity_formula R U y hy

private lemma velocity_smooth (R U : ℝ) (x : Space 3) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞
      (Space.grad (fun y : Space 3 => U * (1 + R ^ 3 / (2 * ‖y‖ ^ 3)) * y 2)) x := by
  exact (flow_smooth R U x hx).congr_of_eventuallyEq (velocity_eventually R U x hx)

private lemma flow_partial (R U : ℝ) (x : Space 3) (hx : x ≠ 0) (i j : Fin 3) :
    Space.deriv j (fun q => flowVelocity R U q i) x =
      -(3 * U * R ^ 3 / (2 * ‖x‖ ^ 5)) *
        (x i * (if j = 2 then 1 else 0) + x 2 * (if j = i then 1 else 0) +
          (if i = 2 then x j else 0)) +
      (15 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 7)) * x j * x i := by
  change fderiv ℝ (EuclideanSpace.proj i ∘ flowVelocity R U) x (Space.basis j) = _
  rw [fderiv_comp x (by fun_prop) ((flow_smooth R U x hx).differentiableAt (by simp))]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  rw [flow_derivative R U x (Space.basis j) hx i]
  simp [Space.basis_apply]

private lemma flow_div_curl (R U : ℝ) (x : Space 3) (hx : x ≠ 0) :
    Space.div (flowVelocity R U) x = 0 ∧ Space.curl (flowVelocity R U) x = 0 := by
  constructor
  · simp only [Space.div, Fin.sum_univ_three]
    rw [flow_partial R U x hx, flow_partial R U x hx, flow_partial R U x hx]
    norm_num
    have hn2 := Space.norm_sq_eq x
    rw [Fin.sum_univ_three] at hn2
    have hn0 := norm_ne_zero_iff.mpr hx
    field_simp
    rw [hn2]
    ring
  · ext i
    fin_cases i <;>
      simp [Space.curl, flow_partial R U x hx] <;> ring

private lemma velocity_div_curl (R U : ℝ) (x : Space 3) (hx : x ≠ 0) :
    let v := Space.grad (fun y : Space 3 => U * (1 + R ^ 3 / (2 * ‖y‖ ^ 3)) * y 2)
    Space.div v x = 0 ∧ Space.curl v x = 0 := by
  intro v
  have hc (i : Fin 3) : fderiv ℝ (fun y => v y i) x =
      fderiv ℝ (fun y => flowVelocity R U y i) x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [velocity_eventually R U x hx] with y hy
    exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) hy
  have hd : Space.div v x = Space.div (flowVelocity R U) x := by
    simp only [Space.div, Space.deriv]
    congr 1
    funext i
    rw [hc]
  have hr : Space.curl v x = Space.curl (flowVelocity R U) x := by
    ext i
    simp only [Space.curl, PiLp.toLp_apply, Space.deriv]
    rw [hc, hc]
  rw [hd, hr]
  exact flow_div_curl R U x hx

private lemma flow_symmetric (R U : ℝ) (x y z : Space 3) (hx : x ≠ 0) :
    ⟪fderiv ℝ (flowVelocity R U) x y, Space.basis.repr z⟫_ℝ =
      ⟪fderiv ℝ (flowVelocity R U) x z, Space.basis.repr y⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, flow_derivative R U x y hx,
    flow_derivative R U x z hx, Space.inner_apply, RCLike.inner_apply]
  ring


private lemma velocity_euler (R U ρ P_inf : ℝ) (x : Space 3) (hx : x ≠ 0) :
    let v := Space.grad (fun y : Space 3 => U * (1 + R ^ 3 / (2 * ‖y‖ ^ 3)) * y 2)
    let p := fun y => P_inf + ρ * U ^ 2 / 2 - ρ * ‖v y‖ ^ 2 / 2
    ρ • (fderiv ℝ v x (Space.basis.repr.symm (v x))) = -Space.grad p x := by
  intro v p
  have hv := (velocity_smooth R U x hx).differentiableAt (by simp)
  have he := (velocity_eventually R U x hx).fderiv_eq (𝕜 := ℝ)
  have hpc : p = fun y => P_inf + ρ * U ^ 2 / 2 - (ρ / 2) * ‖v y‖ ^ 2 := by
    funext y
    dsimp [p]
    ring
  have hp := (hasFDerivAt_const (P_inf + ρ * U ^ 2 / 2) x).sub
    ((hv.hasFDerivAt.norm_sq).const_mul (ρ / 2))
  change HasFDerivAt (𝕜 := ℝ)
    (fun y => P_inf + ρ * U ^ 2 / 2 - (ρ / 2) * ‖v y‖ ^ 2) _ x at hp
  apply ext_inner_right ℝ
  intro w
  obtain ⟨y, rfl⟩ := Space.basis.repr.surjective w
  rw [inner_smul_left, inner_neg_left, Space.grad_inner_repr_eq, hpc, hp.fderiv]
  simp only [sub_apply, zero_apply, smul_apply, smul_eq_mul]
  simp only [conj_trivial, Fin.isValue, ContinuousLinearMap.comp_apply,
    coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat, zero_sub, neg_neg]
  rw [he]
  rw [flow_symmetric R U x (Space.basis.repr.symm (v x)) y hx]
  rw [Space.basis.repr.apply_symm_apply]
  rw [real_inner_comm]
  ring

private noncomputable def radial (θ α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos α, Real.sin θ * Real.sin α, Real.cos θ]

private noncomputable def polar (θ α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ * Real.cos α, Real.cos θ * Real.sin α, -Real.sin θ]

private noncomputable def spherePoint (r θ α : ℝ) : Space 3 :=
  Space.basis.repr.symm (r • radial θ α)

private lemma radial_inner (θ α : ℝ) : ⟪radial θ α, radial θ α⟫_ℝ = 1 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three]
  change (Real.sin θ * Real.cos α) * (Real.sin θ * Real.cos α) +
    (Real.sin θ * Real.sin α) * (Real.sin θ * Real.sin α) + Real.cos θ * Real.cos θ = 1
  calc
    _ = Real.sin θ ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) + Real.cos θ ^ 2 := by ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq, mul_one, Real.sin_sq_add_cos_sq]

private lemma radial_polar_inner (θ α : ℝ) : ⟪radial θ α, polar θ α⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three]
  change (Real.cos θ * Real.cos α) * (Real.sin θ * Real.cos α) +
    (Real.cos θ * Real.sin α) * (Real.sin θ * Real.sin α) + (-Real.sin θ) * Real.cos θ = 0
  calc
    _ = Real.sin θ * Real.cos θ * (Real.sin α ^ 2 + Real.cos α ^ 2 - 1) := by ring
    _ = 0 := by rw [Real.sin_sq_add_cos_sq]; ring

private lemma sphere_norm (r θ α : ℝ) (hr : 0 ≤ r) : ‖spherePoint r θ α‖ = r := by
  have hn : ‖radial θ α‖ = 1 := by
    have h := radial_inner θ α
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (radial θ α)]
  simp [spherePoint, norm_smul, abs_of_nonneg hr, hn]

private lemma sphere_velocity (R U r θ α : ℝ) (hr : 0 < r) :
    Space.grad (fun y : Space 3 => U * (1 + R ^ 3 / (2 * ‖y‖ ^ 3)) * y 2)
      (spherePoint r θ α) =
    (U * (1 + R ^ 3 / (2 * r ^ 3))) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) -
      (3 * U * R ^ 3 * Real.cos θ / (2 * r ^ 3)) • radial θ α := by
  have hn := sphere_norm r θ α hr.le
  have hx : spherePoint r θ α ≠ 0 := by
    intro h
    simp [h] at hn
    linarith
  rw [velocity_formula R U _ hx, hn]
  simp only [spherePoint, Space.basis_repr_symm_apply, PiLp.smul_apply, smul_eq_mul,
    radial, Matrix.cons_val_two, Space.basis.repr.apply_symm_apply]
  ext i
  simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp

private lemma sphere_components (R U r θ α : ℝ) (hr : 0 < r) :
    let φ := fun y : Space 3 => U * (1 + R ^ 3 / (2 * ‖y‖ ^ 3)) * y 2
    φ (spherePoint r θ α) = U * (r + R ^ 3 / (2 * r ^ 2)) * Real.cos θ ∧
    ⟪Space.grad φ (spherePoint r θ α), radial θ α⟫_ℝ =
      U * (1 - R ^ 3 / r ^ 3) * Real.cos θ ∧
    ⟪Space.grad φ (spherePoint r θ α), polar θ α⟫_ℝ =
      -U * (1 + R ^ 3 / (2 * r ^ 3)) * Real.sin θ := by
  intro φ
  refine ⟨?_, ?_, ?_⟩
  · dsimp [φ]
    rw [sphere_norm r θ α hr.le]
    simp [spherePoint, radial]
    field_simp
  · rw [sphere_velocity R U r θ α hr]
    simp only [inner_sub_left, inner_smul_left, radial_inner,
      EuclideanSpace.inner_single_left, mul_one]
    simp [radial]
    field_simp
    ring
  · rw [sphere_velocity R U r θ α hr]
    simp only [inner_sub_left, inner_smul_left, radial_polar_inner,
      EuclideanSpace.inner_single_left, mul_zero, sub_zero]
    simp [polar]

private lemma boundary_normal (R U : ℝ) (hR : 0 < R) (x : Space 3) (hx : ‖x‖ = R) :
    ⟪Space.grad (fun y : Space 3 => U * (1 + R ^ 3 / (2 * ‖y‖ ^ 3)) * y 2) x,
      R⁻¹ • Space.basis.repr x⟫_ℝ = 0 := by
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx
    linarith
  have hn : ⟪Space.basis.repr x, Space.basis.repr x⟫_ℝ = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, Space.basis.repr.norm_map, hx]
  rw [velocity_formula R U x hx0, hx]
  simp only [inner_sub_left, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, Space.basis_repr_apply, hn]
  simp
  field_simp
  norm_num

private lemma polar_inner (θ α : ℝ) : ⟪polar θ α, polar θ α⟫_ℝ = 1 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three]
  change (Real.cos θ * Real.cos α) * (Real.cos θ * Real.cos α) +
    (Real.cos θ * Real.sin α) * (Real.cos θ * Real.sin α) + (-Real.sin θ) * (-Real.sin θ) = 1
  calc
    _ = Real.cos θ ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) + Real.sin θ ^ 2 := by ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq, mul_one, add_comm, Real.sin_sq_add_cos_sq]

private lemma boundary_velocity (R U θ α : ℝ) (hR : 0 < R) :
    Space.grad (fun y : Space 3 => U * (1 + R ^ 3 / (2 * ‖y‖ ^ 3)) * y 2)
      (spherePoint R θ α) = (-3 * U * Real.sin θ / 2) • polar θ α := by
  rw [sphere_velocity R U R θ α hR]
  have hA : U * (1 + R ^ 3 / (2 * R ^ 3)) = 3 * U / 2 := by field_simp; ring
  have hB : 3 * U * R ^ 3 * Real.cos θ / (2 * R ^ 3) = 3 * U * Real.cos θ / 2 := by
    field_simp
  rw [hA, hB]
  ext i
  fin_cases i
  · simp [radial, polar, smul_eq_mul, PiLp.smul_apply, PiLp.sub_apply]
    ring
  · simp [radial, polar, smul_eq_mul, PiLp.smul_apply, PiLp.sub_apply]
    ring
  · suffices h : 3 * U / 2 - 3 * U * Real.cos θ / 2 * Real.cos θ =
        (-3 * U * Real.sin θ / 2) * (-Real.sin θ) by
      simpa [radial, polar, smul_eq_mul] using h
    have hs : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    calc
      _ = 3 * U / 2 * (1 - Real.cos θ ^ 2) := by ring
      _ = _ := by rw [hs]; ring

private lemma surface_fields (R U ρ P_inf θ α : ℝ) (hR : 0 < R) (hU : 0 < U) :
    let v := Space.grad (fun y : Space 3 => U * (1 + R ^ 3 / (2 * ‖y‖ ^ 3)) * y 2)
    let p := fun y => P_inf + ρ * U ^ 2 / 2 - ρ * ‖v y‖ ^ 2 / 2
    ‖v (spherePoint R θ α)‖ = 3 * U * |Real.sin θ| / 2 ∧
      p (spherePoint R θ α) =
        P_inf + ρ * U ^ 2 / 2 * (1 - (9 : ℝ) / 4 * Real.sin θ ^ 2) ∧
      p (spherePoint R θ α) = p (spherePoint R (Real.pi - θ) α) := by
  intro v p
  have hs (β : ℝ) : ‖v (spherePoint R β α)‖ = 3 * U * |Real.sin β| / 2 := by
    have hnβ : ‖polar β α‖ = 1 := by
      have h := polar_inner β α
      rw [real_inner_self_eq_norm_sq] at h
      nlinarith [norm_nonneg (polar β α)]
    dsimp [v]
    rw [boundary_velocity R U β α hR]
    simp [norm_smul, hnβ, abs_of_pos hU]
  refine ⟨hs θ, ?_, ?_⟩
  · dsimp [p]
    rw [hs θ]
    simp only [mul_pow, div_pow, sq_abs]
    ring
  · dsimp [p]
    rw [hs θ, hs (Real.pi - θ), Real.sin_pi_sub]

private lemma flow_bound (R U : ℝ) (hR : 0 < R) (hU : 0 < U) (x : Space 3) (hx : x ≠ 0) :
    ‖flowVelocity R U x - U • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ ≤
      2 * U * R ^ 3 / ‖x‖ ^ 3 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have he : flowVelocity R U x - U • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) =
      (U * R ^ 3 / (2 * ‖x‖ ^ 3)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) -
        (3 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 5)) • Space.basis.repr x := by
    unfold flowVelocity
    ext i
    simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [he]
  calc
    _ ≤ ‖(U * R ^ 3 / (2 * ‖x‖ ^ 3)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ +
        ‖(3 * U * R ^ 3 * x 2 / (2 * ‖x‖ ^ 5)) • Space.basis.repr x‖ := norm_sub_le _ _
    _ = U * R ^ 3 / (2 * ‖x‖ ^ 3) +
        (3 * U * R ^ 3 * |x 2| / (2 * ‖x‖ ^ 5)) * ‖x‖ := by
      simp [norm_smul, abs_of_pos hU, abs_of_pos hR, Space.basis.repr.norm_map]
    _ ≤ U * R ^ 3 / (2 * ‖x‖ ^ 3) +
        (3 * U * R ^ 3 * ‖x‖ / (2 * ‖x‖ ^ 5)) * ‖x‖ := by
      gcongr
      exact Space.abs_eval_le_norm x 2
    _ = 2 * U * R ^ 3 / ‖x‖ ^ 3 := by field_simp; ring


private lemma velocity_limit (R U : ℝ) (hR : 0 < R) (hU : 0 < U) :
    Filter.Tendsto
      (Space.grad (fun y : Space 3 => U * (1 + R ^ 3 / (2 * ‖y‖ ^ 3)) * y 2))
      (Filter.comap (fun x : Space 3 => ‖x‖) Filter.atTop)
      (𝓝 (U • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) := by
  have hn : Filter.Tendsto (fun x : Space 3 => ‖x‖)
      (Filter.comap (fun x : Space 3 => ‖x‖) Filter.atTop) Filter.atTop := Filter.tendsto_comap
  have hg : Filter.Tendsto (fun x : Space 3 => 2 * U * R ^ 3 / ‖x‖ ^ 3)
      (Filter.comap (fun x : Space 3 => ‖x‖) Filter.atTop) (𝓝 0) := by
    have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hn
    simpa [div_eq_mul_inv, inv_pow] using (hi.pow 3).const_mul (2 * U * R ^ 3)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hg
  filter_upwards [hn.eventually_gt_atTop 0] with x hx
  rw [velocity_formula R U x (norm_pos_iff.mp hx)]
  exact flow_bound R U hR hU x (norm_pos_iff.mp hx)

private lemma pressure_limit (R U ρ P_inf : ℝ) (hR : 0 < R) (hU : 0 < U) :
    let v := Space.grad (fun y : Space 3 => U * (1 + R ^ 3 / (2 * ‖y‖ ^ 3)) * y 2)
    Filter.Tendsto (fun x => P_inf + ρ * U ^ 2 / 2 - ρ * ‖v x‖ ^ 2 / 2)
      (Filter.comap (fun x : Space 3 => ‖x‖) Filter.atTop) (𝓝 P_inf) := by
  intro v
  have hn := (velocity_limit R U hR hU).norm
  have hp := Filter.Tendsto.sub
    (tendsto_const_nhds (x := P_inf + ρ * U ^ 2 / 2))
    (((hn.pow 2).const_mul ρ).div_const 2)
  simpa [norm_smul, abs_of_pos hU] using hp

private lemma radial_integral (θ : ℝ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi), radial θ α) =
      (2 * Real.pi * Real.cos θ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have hc : Continuous (radial θ) := by
    unfold radial
    fun_prop
  ext i
  change (EuclideanSpace.proj i) (∫ α in (0 : ℝ)..(2 * Real.pi), radial θ α) = _
  rw [← (EuclideanSpace.proj i).intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  fin_cases i <;>
    simp [radial, intervalIntegral.integral_const_mul, integral_cos, integral_sin,
      Real.sin_two_pi, Real.cos_two_pi]

private lemma pressure_force (R U ρ P_inf : ℝ) (hR : 0 < R) (hU : 0 < U) :
    let v := Space.grad (fun y : Space 3 => U * (1 + R ^ 3 / (2 * ‖y‖ ^ 3)) * y 2)
    let p := fun y => P_inf + ρ * U ^ 2 / 2 - ρ * ‖v y‖ ^ 2 / 2;
    -(∫ θ in (0 : ℝ)..Real.pi, ∫ α in (0 : ℝ)..(2 * Real.pi),
      (p (spherePoint R θ α) * R ^ 2 * Real.sin θ) •
        (R⁻¹ • Space.basis.repr (spherePoint R θ α))) = 0 := by
  intro v p
  let q := fun θ => P_inf + ρ * U ^ 2 / 2 * (1 - (9 : ℝ) / 4 * Real.sin θ ^ 2)
  have hp (θ α : ℝ) : p (spherePoint R θ α) = q θ :=
    (surface_fields R U ρ P_inf θ α hR hU).2.1
  have hn (θ α : ℝ) : R⁻¹ • Space.basis.repr (spherePoint R θ α) = radial θ α := by
    simp [spherePoint, smul_smul, hR.ne']
  simp_rw [hp, hn, intervalIntegral.integral_smul, radial_integral, smul_smul]
  rw [intervalIntegral.integral_smul_const]
  let f := fun θ => (q θ * R ^ 2 * Real.sin θ) * (2 * Real.pi * Real.cos θ)
  have hr (θ : ℝ) : f (Real.pi - θ) = -f θ := by
    dsimp [f, q]
    rw [Real.sin_pi_sub, Real.cos_pi_sub]
    ring
  have hi := intervalIntegral.integral_comp_sub_left (f := f)
    (a := (0 : ℝ)) (b := Real.pi) (d := Real.pi)
  simp only [sub_self, sub_zero] at hi
  simp_rw [hr, intervalIntegral.integral_neg] at hi
  have hz : (∫ θ in (0 : ℝ)..Real.pi, f θ) = 0 := by linarith
  change -((∫ θ in (0 : ℝ)..Real.pi, f θ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0
  rw [hz]
  simp



/-- For `R, U, ρ > 0` and arbitrary `P_inf`, the potential flow past a sphere of radius `R`
has zero total pressure force. The Cartesian potential
`φ x = U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3)) * x 2` is
`U * (r + R ^ 3 / (2 * r ^ 2)) * cos θ` in spherical coordinates with polar axis `e_z`.
The same gradient velocity and Bernoulli pressure are used in the exterior and on the sphere.

1. The fields are smooth on an open neighbourhood of the closed exterior, the velocity has zero
   divergence and curl there, and `ρ * (v · ∇) v = -∇p` holds in the exterior without body force.
2. The radial and polar velocity components have the stated potential-flow formulas, the boundary
   normal velocity is zero, and the velocity and pressure tend to `U e_z` and `P_inf` as `‖x‖ → ∞`.
3. The surface speed is `3 * U * |sin θ| / 2`, the surface pressure is
   `P_inf + ρ * U ^ 2 / 2 * (1 - 9 / 4 * sin θ ^ 2)`, and it is invariant under `θ ↦ π - θ`.
4. The complete vector pressure force vanishes. Its spherical parametrization uses outward normal
   `n = x / R`, inclination `θ ∈ [0, π]`, azimuth `α ∈ [0, 2π]`, and area element
   `R ^ 2 * sin θ dα dθ`.

Source: D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, §§2.3.2–2.3.3,
Eqs. (2.27)–(2.31), pp. 34–39; Cambridge University Press, Lectures on Theoretical Physics,
Volume 4. -/
public theorem dAlembert_sphere {R U ρ P_inf : ℝ}
    (hR : 0 < R) (hU : 0 < U) (hρ : 0 < ρ) :
    let D : Set (Space 3) := {x | R < ‖x‖}
    let φ : Space 3 → ℝ := fun x => U * (1 + R ^ 3 / (2 * ‖x‖ ^ 3)) * x 2
    let v : Space 3 → EuclideanSpace ℝ (Fin 3) := Space.grad φ
    let p : Space 3 → ℝ := fun x => P_inf + ρ * U ^ 2 / 2 - ρ * ‖v x‖ ^ 2 / 2
    let e_z : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let e_r : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun θ α =>
      WithLp.toLp 2 ![Real.sin θ * Real.cos α, Real.sin θ * Real.sin α, Real.cos θ]
    let e_θ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun θ α =>
      WithLp.toLp 2 ![Real.cos θ * Real.cos α, Real.cos θ * Real.sin α, -Real.sin θ]
    let σ : ℝ → ℝ → ℝ → Space 3 := fun r θ α => Space.basis.repr.symm (r • e_r θ α)
    (∃ N : Set (Space 3), IsOpen N ∧ closure D ⊆ N ∧
      ContDiffOn ℝ ∞ v N ∧ ContDiffOn ℝ ∞ p N ∧
      ∀ x ∈ N, Space.div v x = 0 ∧ Space.curl v x = 0) ∧
    (∀ x ∈ D, ρ • (fderiv ℝ v x (Space.basis.repr.symm (v x))) = -Space.grad p x) ∧
    (∀ (r θ α : ℝ), R ≤ r → θ ∈ Icc 0 Real.pi →
      φ (σ r θ α) = U * (r + R ^ 3 / (2 * r ^ 2)) * Real.cos θ ∧
      ⟪v (σ r θ α), e_r θ α⟫_ℝ = U * (1 - R ^ 3 / r ^ 3) * Real.cos θ ∧
      ⟪v (σ r θ α), e_θ θ α⟫_ℝ = -U * (1 + R ^ 3 / (2 * r ^ 3)) * Real.sin θ) ∧
    (∀ x : Space 3, ‖x‖ = R → ⟪v x, R⁻¹ • Space.basis.repr x⟫_ℝ = 0) ∧
    Tendsto v (comap (fun x : Space 3 => ‖x‖) atTop) (𝓝 (U • e_z)) ∧
    Tendsto p (comap (fun x : Space 3 => ‖x‖) atTop) (𝓝 P_inf) ∧
    (∀ (θ α : ℝ), θ ∈ Icc 0 Real.pi →
      ‖v (σ R θ α)‖ = 3 * U * |Real.sin θ| / 2 ∧
      p (σ R θ α) = P_inf + ρ * U ^ 2 / 2 * (1 - (9 : ℝ) / 4 * Real.sin θ ^ 2) ∧
      p (σ R θ α) = p (σ R (Real.pi - θ) α)) ∧
    -(∫ θ in (0 : ℝ)..Real.pi, ∫ α in (0 : ℝ)..(2 * Real.pi),
      (p (σ R θ α) * R ^ 2 * Real.sin θ) •
        (R⁻¹ • Space.basis.repr (σ R θ α))) = 0
    := by
  have : 0 < ρ := hρ
  intro D φ v p e_z e_r e_θ σ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let N : Set (Space 3) := {x | 0 < ‖x‖}
    have hcl : closure D ⊆ {x : Space 3 | R ≤ ‖x‖} :=
      closure_minimal (fun x hx => show R ≤ ‖x‖ from le_of_lt hx)
        (isClosed_le continuous_const continuous_norm)
    refine ⟨N, isOpen_lt continuous_const continuous_norm, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact hR.trans_le (hcl hx)
    · intro x hx
      exact (velocity_smooth R U x (norm_pos_iff.mp hx)).contDiffWithinAt
    · intro x hx
      have hv : ContDiffAt ℝ ∞ v x := velocity_smooth R U x (norm_pos_iff.mp hx)
      have hv2 : ContDiffAt ℝ ∞ (fun y => ‖v y‖ ^ 2) x := hv.norm_sq ℝ
      have hp : ContDiffAt ℝ ∞ p x := by
        dsimp [p]
        fun_prop
      exact hp.contDiffWithinAt
    · intro x hx
      exact velocity_div_curl R U x (norm_pos_iff.mp hx)
  · intro x hx
    exact velocity_euler R U ρ P_inf x (norm_pos_iff.mp (hR.trans hx))
  · intro r θ α hr _
    exact sphere_components R U r θ α (hR.trans_le hr)
  · intro x hx
    exact boundary_normal R U hR x hx
  · exact velocity_limit R U hR hU
  · exact pressure_limit R U ρ P_inf hR hU
  · intro θ α _
    exact surface_fields R U ρ P_inf θ α hR hU
  · exact pressure_force R U ρ P_inf hR hU

end MathlibExt.Physics
