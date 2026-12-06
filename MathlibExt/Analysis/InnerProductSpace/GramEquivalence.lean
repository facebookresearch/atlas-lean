/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Families with equal Gram matrices are unitarily equivalent

If two finite families `v w : Fin n → V` in the same finite-dimensional complex inner product space
have the same Gram matrix (`⟪v i, v j⟫ = ⟪w i, w j⟫`), then some linear isometry equivalence of
`V` maps each `v i` to `w i`.

The map `∑ cᵢ vᵢ ↦ ∑ cᵢ wᵢ` is a well-defined isometry from the span of the `v i` onto the span of
the `w i`; it extends to all of `V` by `LinearIsometry.extend`.

## Main results

* `LinearIsometryEquiv.exists_apply_eq_of_inner_eq`
-/

@[expose] public section

open scoped InnerProductSpace
open Submodule LinearMap

namespace LinearIsometryEquiv

/-- Two finite families `v`, `w` in the same finite-dimensional complex inner product space, with
`⟪v i, v j⟫ = ⟪w i, w j⟫` for all `i`, `j`, are related by a linear isometry equivalence `U`
with `U (v i) = w i`. -/
theorem exists_apply_eq_of_inner_eq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (v w : Fin n → V)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) :
    ∃ U : V ≃ₗᵢ[ℂ] V, ∀ i, U (v i) = w i := by
  have h' : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ := fun i j => (h i j).symm
  have gram_eq : ∀ (c d : Fin n → ℂ),
      ⟪∑ i, c i • w i, ∑ j, d j • w j⟫_ℂ = ⟪∑ i, c i • v i, ∑ j, d j • v j⟫_ℂ := by
    intro c d
    simp_rw [inner_sum, sum_inner, inner_smul_left, inner_smul_right, h']
  have ker_incl : ∀ (c : Fin n → ℂ), ∑ i, c i • v i = 0 → ∑ i, c i • w i = 0 := by
    intro c hc
    have h0 : ⟪∑ i, c i • w i, ∑ j, c j • w j⟫_ℂ = 0 := by
      rw [gram_eq, hc]; simp
    rwa [inner_self_eq_zero] at h0
  let φ : (Fin n → ℂ) →ₗ[ℂ] V :=
    { toFun := fun c => ∑ i : Fin n, c i • v i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [smul_smul, Finset.smul_sum, mul_comm r] }
  let ψ : (Fin n → ℂ) →ₗ[ℂ] V :=
    { toFun := fun c => ∑ i : Fin n, c i • w i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [smul_smul, Finset.smul_sum, mul_comm r] }
  have hker : ker φ ≤ ker ψ := by
    intro c hc
    simp only [mem_ker] at hc ⊢
    exact ker_incl c hc
  let ψ_bar := (ker φ).liftQ ψ hker
  let e := φ.quotKerEquivRange
  let f : ↥(range φ) →ₗ[ℂ] V := ψ_bar.comp e.symm.toLinearMap
  have hf_inner : ∀ (x y : ↥(range φ)),
      ⟪f x, f y⟫_ℂ = ⟪(x : V), (y : V)⟫_ℂ := by
    intro x y
    obtain ⟨cx, hcx⟩ := x.prop
    obtain ⟨cy, hcy⟩ := y.prop
    have hfx : f x = ψ cx := by
      change ψ_bar (e.symm x) = ψ cx
      suffices hsuff : e.symm x = Submodule.Quotient.mk cx by
        rw [hsuff]; rfl
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      have : φ.quotKerEquivRange (Submodule.Quotient.mk cx) = ⟨φ cx, mem_range_self φ cx⟩ := rfl
      rw [this]
      exact Subtype.ext hcx.symm
    have hfy : f y = ψ cy := by
      change ψ_bar (e.symm y) = ψ cy
      suffices hsuff : e.symm y = Submodule.Quotient.mk cy by
        rw [hsuff]; rfl
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      have : φ.quotKerEquivRange (Submodule.Quotient.mk cy) = ⟨φ cy, mem_range_self φ cy⟩ := rfl
      rw [this]
      exact Subtype.ext hcy.symm
    rw [hfx, hfy]
    change ⟪ψ cx, ψ cy⟫_ℂ = ⟪(x : V), (y : V)⟫_ℂ
    rw [show (x : V) = φ cx from hcx.symm, show (y : V) = φ cy from hcy.symm]
    exact gram_eq cx cy
  let L : ↥(range φ) →ₗᵢ[ℂ] V := f.isometryOfInner hf_inner
  let U₀ : V →ₗᵢ[ℂ] V := L.extend
  let U : V ≃ₗᵢ[ℂ] V := U₀.toLinearIsometryEquiv rfl
  have phi_ei (i : Fin n) : φ (fun j => if j = i then (1 : ℂ) else 0) = v i := by
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (∑ j : Fin n, (if j = i then (1 : ℂ) else 0) • v j) =
      (∑ j : Fin n, if j = i then v j else 0) from by
      congr 1; ext j; split_ifs <;> simp]
    simp [Finset.sum_ite_eq', Finset.mem_univ]
  have psi_ei (i : Fin n) : ψ (fun j => if j = i then (1 : ℂ) else 0) = w i := by
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (∑ j : Fin n, (if j = i then (1 : ℂ) else 0) • w j) =
      (∑ j : Fin n, if j = i then w j else 0) from by
      congr 1; ext j; split_ifs <;> simp]
    simp [Finset.sum_ite_eq', Finset.mem_univ]
  refine ⟨U, fun i => ?_⟩
  set ei : Fin n → ℂ := fun j => if j = i then 1 else 0
  have hvi_mem : v i ∈ range φ := ⟨ei, phi_ei i⟩
  change U₀ (v i) = w i
  have hext : U₀ (v i) = L ⟨v i, hvi_mem⟩ := LinearIsometry.extend_apply L ⟨v i, hvi_mem⟩
  rw [hext]
  change f ⟨v i, hvi_mem⟩ = w i
  change ψ_bar (e.symm ⟨v i, hvi_mem⟩) = w i
  suffices hsuff : e.symm ⟨v i, hvi_mem⟩ = Submodule.Quotient.mk ei by
    rw [hsuff]
    change ψ ei = w i
    exact psi_ei i
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  have : φ.quotKerEquivRange (Submodule.Quotient.mk ei) =
    ⟨φ ei, mem_range_self φ ei⟩ := rfl
  rw [this]
  exact Subtype.ext (phi_ei i).symm

end LinearIsometryEquiv
