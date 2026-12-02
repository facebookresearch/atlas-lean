/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.ControlBarrierFunction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set MathlibExt.Analysis.Control
open scoped ContDiff InnerProductSpace

private abbrev D : Set ℝ := Ioo (-1) 2

private theorem cubic_derivative (x : ℝ) :
    fderiv ℝ (fun s : ℝ ↦ s ^ 3) x 1 = 3 * x ^ 2 := by
  rw [(hasDerivAt_pow 3 x).hasFDerivAt.fderiv]
  norm_num [ContinuousLinearMap.smulRight_apply]

private theorem cubic_admissible (x : ℝ) (hx : x ∈ D) :
    -(x ^ 3) ≤ fderiv ℝ (fun s : ℝ ↦ s ^ 3) x 1 := by
  rw [cubic_derivative]
  have hx' : 0 ≤ x + 3 := by linarith [hx.1]
  nlinarith [mul_nonneg hx' (sq_nonneg x)]

private theorem unit_speed : IsIntegralCurveOn (id : ℝ → ℝ) (fun _ _ ↦ 1) (Icc 0 1) :=
  fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt

private theorem unit_speed_in_domain : MapsTo (id : ℝ → ℝ) (Icc 0 1) D := by
  intro t ht
  change -1 < t ∧ t < 2
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

-- Independent trajectory check: x(t) = t, h(x) = x³, with h′(0) = 0.
-- The trajectory is safe through time 1, whereas negative states in the domain are unsafe.
example : fderiv ℝ (fun x : ℝ ↦ x ^ 3) 0 1 = 0 ∧
    MapsTo (id : ℝ → ℝ) (Icc 0 1) {x ∈ D | 0 ≤ x ^ 3} ∧
    (-1 / 2 : ℝ) ∈ D ∧ (-1 / 2 : ℝ) ∉ {x ∈ D | 0 ≤ x ^ 3} := by
  refine ⟨by rw [cubic_derivative]; norm_num, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨unit_speed_in_domain ht, pow_nonneg ht.1 3⟩
  · norm_num [D, mem_Ioo]
  · norm_num [D, mem_Ioo]

-- Independent active-constraint check: 2u ≥ 2 and nominal input 0 give u* = 1.
example (u : ℝ) :
    (2 ≤ 2 * u ∧ IsMinOn (fun v : ℝ ↦ ‖v - 0‖ ^ 2 / 2) {v | 2 ≤ 2 * v} u) ↔ u = 1 := by
  simp only [isMinOn_iff, mem_ofPred_eq, sub_zero, Real.norm_eq_abs, sq_abs]
  constructor
  · rintro ⟨hu, hm⟩
    have h := hm 1 (by norm_num)
    nlinarith [sq_nonneg (u - 1)]
  · rintro rfl
    refine ⟨by norm_num, fun v hv ↦ ?_⟩
    nlinarith [sq_nonneg (v - 1)]

-- An already feasible nominal input is unchanged, both for the nonzero row and for the zero row.
example (a u₀ u : ℝ) (ha : (a = 2 ∧ u₀ = 3) ∨ (a = 0 ∧ u₀ = -3)) :
    (a ≤ a * u ∧ IsMinOn (fun v : ℝ ↦ ‖v - u₀‖ ^ 2 / 2) {v | a ≤ a * v} u) ↔ u = u₀ := by
  have h₀ : a ≤ a * u₀ := by rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  simp only [isMinOn_iff, mem_ofPred_eq, Real.norm_eq_abs, sq_abs]
  constructor
  · rintro ⟨_, hm⟩
    have h := hm u₀ h₀
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  · intro hu
    subst u
    exact ⟨h₀, fun v _ ↦ by simpa using div_nonneg (sq_nonneg (v - u₀)) (by norm_num)⟩

-- An infeasible zero row has no feasible inputs, hence no minimizer.
example : {v : ℝ | 1 ≤ 0 * v} = ∅ := by
  ext v
  norm_num

-- Client: the theorem applies at a boundary where the derivative of the barrier vanishes.
example : MapsTo (id : ℝ → ℝ) (Icc 0 1 ∩ Ici 0) {x ∈ D | 0 ≤ x ^ 3} := by
  have h := control_barrier_forward_invariant_and_filter
    (D := D) (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun _ ↦ (0 : ℝ →L[ℝ] ℝ))
    (h := fun x ↦ x ^ 3) (α := id) isOpen_Ioo
    (LocallyLipschitz.const _).locallyLipschitzOn (LocallyLipschitz.const _).locallyLipschitzOn
    (contDiff_id.pow 3).contDiffOn strictMono_id rfl
  refine h.1 (fun _ ↦ 0) (LocallyLipschitz.const _).locallyLipschitzOn (fun x hx ↦ ?_)
    (Icc 0 1) ordConnected_Icc (by norm_num) id ?_ unit_speed_in_domain ?_
  · simpa using cubic_admissible x hx
  · simpa using unit_speed
  · norm_num [D, mem_Ioo]

-- Client: at x = -1 with drift -1, h(x) = x and g(x)u = 2u, the formula gives u* = 1.
example (u : ℝ) :
    (u ∈ {v : ℝ | 2 ≤ 2 * v} ∧ IsMinOn (fun v : ℝ ↦ ‖v - 0‖ ^ 2 / 2) {v | 2 ≤ 2 * v} u) ↔
      u = 1 := by
  let g : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have h := control_barrier_forward_invariant_and_filter
    (D := Ioo (-2) 2) (f := fun _ : ℝ ↦ (-1 : ℝ)) (g := fun _ ↦ g)
    (h := id) (α := id) isOpen_Ioo
    (LocallyLipschitz.const _).locallyLipschitzOn (LocallyLipschitz.const _).locallyLipschitzOn
    contDiff_id.contDiffOn strictMono_id rfl
  have hx : (-1 : ℝ) ∈ Ioo (-2) 2 := by norm_num
  have ha : (InnerProductSpace.toDual ℝ ℝ).symm ((fderiv ℝ id (-1 : ℝ)).comp g) = 2 := by
    have he := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := (1 : ℝ))
      (y := (fderiv ℝ id (-1 : ℝ)).comp g)
    simpa [fderiv_id, g, RCLike.inner_apply] using he
  have hk : {v : ℝ | -(-1 : ℝ) ≤ fderiv ℝ id (-1 : ℝ) (-1 + g v)} = {v | 2 ≤ 2 * v} := by
    ext v
    simp only [mem_ofPred_eq, fderiv_id, ContinuousLinearMap.id_apply, g, smul_apply, smul_eq_mul]
    constructor <;> intro hv <;> linarith
  have hresult := h.2 (-1) hx 0 u
  dsimp only at hresult
  rw [ha] at hresult
  simp only [id_eq] at hresult
  rw [hk] at hresult
  norm_num [fderiv_id, Real.norm_eq_abs, RCLike.inner_apply] at hresult ⊢
  exact hresult
