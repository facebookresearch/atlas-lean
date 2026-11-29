/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.SturmBoundGamma0
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Spaces of modular forms on arithmetic subgroups are finite-dimensional

For an arithmetic subgroup `𝒢` of `GL(2, ℝ)` of determinant one with `1` as a strict period:

* `ModularForm.finiteDimensional_of_isArithmetic`: the modular forms of weight `k` on `𝒢` form a
  finite-dimensional complex vector space, as the Sturm bound
  `ModularForm.sturm_bound_of_isArithmetic` makes the map to the first `q`-expansion
  coefficients injective;
* `CuspForm.finiteDimensional_of_isArithmetic`: so do the cusp forms, as they embed in the modular
  forms.

For `Γ₁(N)`, `N ≥ 1`, this gives the Sturm bound `ModularForm.sturm_bound_Gamma1` and the
instances `ModularForm.instFiniteDimensionalGamma1` and `CuspForm.instFiniteDimensionalGamma1`.
-/

public section

set_option autoImplicit false

open UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace ModularForm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.HasDetOne] {k : ℤ}

/-- The first `B + 1` coefficients of the period-`1` `q`-expansion, as a linear map. -/
private noncomputable def qExpansionCoeffsₗ (h1 : (1 : ℝ) ∈ 𝒢.strictPeriods) (B : ℕ) :
    ModularForm 𝒢 k →ₗ[ℂ] (Fin (B + 1) → ℂ) where
  toFun f i := (qExpansion 1 f).coeff i
  map_add' f g := by
    funext i
    simp only [Pi.add_apply]
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos h1 f g, map_add]
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1 c f, map_smul,
      smul_eq_mul]

/-- **Modular forms on an arithmetic subgroup form a finite-dimensional space.** For an
arithmetic subgroup `𝒢` of `GL(2, ℝ)` of determinant one with `1` as a strict period, the modular
forms of weight `k` on `𝒢` form a finite-dimensional complex vector space: by the Sturm bound
(`ModularForm.sturm_bound_of_isArithmetic`), a form is determined by the first
`(k * [𝒮ℒ : 𝒮ℒ ∩ 𝒢]).toNat / 12 + 1` coefficients of its `q`-expansion, with `𝒮ℒ` the image of
`SL(2, ℤ)` and `[𝒮ℒ : 𝒮ℒ ∩ 𝒢]` the relative index `𝒢.relIndex 𝒮ℒ`. -/
theorem finiteDimensional_of_isArithmetic [𝒢.IsArithmetic] (h1 : (1 : ℝ) ∈ 𝒢.strictPeriods) :
    FiniteDimensional ℂ (ModularForm 𝒢 k) := by
  set B := (k * 𝒢.relIndex 𝒮ℒ).toNat / 12
  refine Module.Finite.of_injective (qExpansionCoeffsₗ h1 B) ?_
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  refine sturm_bound_of_isArithmetic h1 fun n hn => ?_
  have := congrFun hf ⟨n, Nat.lt_succ_of_le hn⟩
  simpa [qExpansionCoeffsₗ] using this

/-- **Sturm bound for `Γ₁(N)`.** For `N ≥ 1`, a modular form on `Γ₁(N)` of weight `k` whose
`q`-expansion coefficients vanish for every `n ≤ (k * [SL(2, ℤ) : Γ₁(N)]).toNat / 12` is zero.
For negative `k` the bound is `0`, so this requires the constant coefficient to vanish. -/
theorem sturm_bound_Gamma1 (N : ℕ) [NeZero N]
    (f : ModularForm (CongruenceSubgroup.Gamma1 N) k)
    (h : ∀ n : ℕ, n ≤ (k * (CongruenceSubgroup.Gamma1 N).index).toNat / 12 →
      (qExpansion 1 f).coeff n = 0) : f = 0 := by
  have h1 : (1 : ℝ) ∈
      (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp [CongruenceSubgroup.strictPeriods_Gamma1]
  refine sturm_bound_of_isArithmetic h1 ?_
  rw [← Subgroup.index_comap, Subgroup.comap_map_eq_self_of_injective
    Matrix.SpecialLinearGroup.mapGL_injective]
  exact h

/-- The modular forms of weight `k` on `Γ₁(N)`, `N ≥ 1`, form a finite-dimensional complex vector
space. -/
instance instFiniteDimensionalGamma1 (N : ℕ) [NeZero N] :
    FiniteDimensional ℂ (ModularForm (CongruenceSubgroup.Gamma1 N) k) :=
  finiteDimensional_of_isArithmetic (𝒢 := (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)))
    (by simp [CongruenceSubgroup.strictPeriods_Gamma1])

end ModularForm

namespace CuspForm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.HasDetOne] {k : ℤ}

/-- **Cusp forms on an arithmetic subgroup form a finite-dimensional space.** For an arithmetic
subgroup `𝒢` of `GL(2, ℝ)` of determinant one with `1` as a strict period, the cusp forms of
weight `k` on `𝒢` form a finite-dimensional complex vector space, as they embed linearly in the
modular forms (`CuspForm.toModularFormₗ`), which do
(`ModularForm.finiteDimensional_of_isArithmetic`). -/
theorem finiteDimensional_of_isArithmetic [𝒢.IsArithmetic]
    (h1 : (1 : ℝ) ∈ 𝒢.strictPeriods) : FiniteDimensional ℂ (CuspForm 𝒢 k) :=
  have := ModularForm.finiteDimensional_of_isArithmetic (k := k) h1
  Module.Finite.of_injective CuspForm.toModularFormₗ CuspForm.toModularFormₗ_injective

/-- The cusp forms of weight `k` on `Γ₁(N)`, `N ≥ 1`, form a finite-dimensional complex vector
space. -/
instance instFiniteDimensionalGamma1 (N : ℕ) [NeZero N] :
    FiniteDimensional ℂ (CuspForm (CongruenceSubgroup.Gamma1 N) k) :=
  finiteDimensional_of_isArithmetic (𝒢 := (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)))
    (by simp [CongruenceSubgroup.strictPeriods_Gamma1])

end CuspForm
