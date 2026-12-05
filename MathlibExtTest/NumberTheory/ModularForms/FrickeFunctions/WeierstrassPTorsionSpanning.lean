/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.WeierstrassPTorsionSpanning

/-! # Tests for weight-two forms for `Γ(N)` as cusp forms plus combinations of the `℘_v` -/

@[expose] public section

open Complex CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace WLight

/-- When the first coordinate of the label is nonzero, the value at `i∞` is `1 / 12`. -/
example (N : ℕ) [NeZero N] {v : Fin 2 → ZMod N} (hv : v ≠ 0) (h : v 0 ≠ 0) :
    valueAtInfty (weierstrassTorsion N v) = 1 / 12 := by
  rw [valueAtInfty_weierstrassTorsion hv]
  simp [weierstrassTorsionCoeff, h]

/-- At the label `(0, 1)` modulo `3` the value at `i∞` is `1 / 12 + ζ / (1 - ζ) ^ 2`,
`ζ = exp (2πi / 3)`. -/
example : valueAtInfty (weierstrassTorsion 3 ![0, 1]) =
    1 / 12 + cexp (2 * π * I / 3) / (1 - cexp (2 * π * I / 3)) ^ 2 := by
  have hv : (![0, 1] : Fin 2 → ZMod 3) ≠ 0 := by decide
  have h1 : (1 : ZMod 3).val = 1 := rfl
  rw [valueAtInfty_weierstrassTorsion hv]
  simp [weierstrassTorsionCoeff, h1]

/-- The value of `℘_v` at the cusp `S • ∞ = 0`, `S = !![0, -1; 1, 0]`, is the constant term at
the label `v S = (v 1, -v 0)`. -/
example (N : ℕ) [NeZero N] {v : Fin 2 → ZMod N} (hv : v ≠ 0) :
    valueAtInfty (weierstrassTorsion N v ∣[(2 : ℤ)] ModularGroup.S) =
      weierstrassTorsionCoeff N ![v 1, -v 0] 0 := by
  rw [valueAtInfty_weierstrassTorsion_slash hv]
  congr 1
  funext i
  fin_cases i <;> simp [labelVecMul_apply, ModularGroup.S]

/-- Every modular form of weight two for `Γ(N)` lies in the span of the cusp forms and the `℘_v`. -/
example (N : ℕ) [NeZero N] (F : ModularForm Γ(N) 2) :
    F ∈ cuspFormSubmodule Γ(N) 2 ⊔ Submodule.span ℂ
      (Set.range fun v : {v : Fin 2 → ZMod N // v ≠ 0} ↦ weierstrassTorsionMF N v.2) := by
  rw [cuspFormSubmodule_sup_span_weierstrassTorsionMF]
  exact Submodule.mem_top

/-- The decomposition, read pointwise: `F τ` is a cusp form's value plus `∑_v W v ℘_v(τ)`. -/
example (N : ℕ) [NeZero N] (F : ModularForm Γ(N) 2) :
    ∃ (W : {v : Fin 2 → ZMod N // v ≠ 0} → ℂ) (g : CuspForm Γ(N) 2), ∀ τ : ℍ,
      F τ = g τ + ∑ v, W v * weierstrassTorsion N v.1 τ := by
  obtain ⟨W, g, hg⟩ := exists_isCuspForm_sub_sum_smul_weierstrassTorsionMF F
  refine ⟨W, g, fun τ ↦ ?_⟩
  have h := congrArg (fun G : ModularForm Γ(N) 2 ↦ G τ) hg
  simp only [CuspForm.toModularFormₗ_apply, FunLike.coe_sub, FunLike.coe_sum, FunLike.coe_smul,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coe_weierstrassTorsionMF] at h
  rw [h]
  ring

end WLight
