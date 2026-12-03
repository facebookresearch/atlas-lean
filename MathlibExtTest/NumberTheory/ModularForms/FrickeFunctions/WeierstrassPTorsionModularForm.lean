/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.WeierstrassPTorsionModularForm

/-! # Tests for the Weierstrass function at `N`-torsion points as a modular form of weight two -/

@[expose] public section

open Complex CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups Manifold

namespace WLight

/-- The modular form takes the value `(2πi)⁻² ℘(ℤτ + ℤ; (a₁ τ + a₂) / N)`. -/
example (N : ℕ) [NeZero N] {v : Fin 2 → ZMod N} (hv : v ≠ 0) (τ : ℍ) :
    weierstrassTorsionMF N hv τ = ((2 * π * I) ^ 2)⁻¹ *
      (periodPairOfTau τ).weierstrassP ((((v 0).val : ℂ) * τ + (v 1).val) / N) := by
  rw [coe_weierstrassTorsionMF, weierstrassTorsion_apply]

/-- Rescaled by `(2πi)²`, the modular form is the Weierstrass function itself. -/
example (N : ℕ) [NeZero N] {v : Fin 2 → ZMod N} (hv : v ≠ 0) (τ : ℍ) :
    ((2 * π * I) ^ 2 • weierstrassTorsionMF N hv) τ =
      (periodPairOfTau τ).weierstrassP ((((v 0).val : ℂ) * τ + (v 1).val) / N) := by
  have h : ((2 * π * I) ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 (by simp [Real.pi_ne_zero, I_ne_zero])
  rw [smul_apply, coe_weierstrassTorsionMF, weierstrassTorsion_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The underlying function is holomorphic on the upper half-plane. -/
example (N : ℕ) [NeZero N] {v : Fin 2 → ZMod N} (hv : v ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (weierstrassTorsion N v) := by
  simpa using ModularFormClass.holo (weierstrassTorsionMF N hv)

/-- The inversion `S = !![0, -1; 1, 0]` sends the label `(v₀, v₁)` to `(v₁, -v₀)`. -/
example (N : ℕ) [NeZero N] (v : Fin 2 → ZMod N) :
    weierstrassTorsion N v ∣[(2 : ℤ)] ModularGroup.S = weierstrassTorsion N ![v 1, -v 0] := by
  rw [weierstrassTorsion_slash]
  congr 1
  funext i
  fin_cases i <;> simp [labelVecMul_apply, ModularGroup.S]

/-- The translation `T = !![1, 1; 0, 1]` sends the label `(v₀, v₁)` to `(v₀, v₀ + v₁)`. -/
example (N : ℕ) [NeZero N] (v : Fin 2 → ZMod N) (τ : ℍ) :
    weierstrassTorsion N v (ModularGroup.T • τ) = weierstrassTorsion N ![v 0, v 0 + v 1] τ := by
  have hv : labelVecMul N v ModularGroup.T = ![v 0, v 0 + v 1] := by
    funext i
    fin_cases i <;> simp [labelVecMul_apply, ModularGroup.T]
  rw [weierstrassTorsion_smul, hv]
  simp [ModularGroup.T]

/-- An element of `Γ(N)` fixes the modular form under the weight-two slash action. -/
example (N : ℕ) [NeZero N] {v : Fin 2 → ZMod N} (hv : v ≠ 0) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ(N)) :
    (weierstrassTorsionMF N hv : ℍ → ℂ) ∣[(2 : ℤ)] γ = weierstrassTorsionMF N hv := by
  obtain ⟨h00, h01, h10, h11⟩ := Gamma_mem.mp hγ
  have hlab : labelVecMul N v γ = v := by
    funext i
    fin_cases i <;> simp [labelVecMul_apply, h00, h01, h10, h11]
  rw [coe_weierstrassTorsionMF, weierstrassTorsion_slash, hlab]

/-- The constant term is `1 / 12` when the first coordinate of the label is nonzero. -/
example (N : ℕ) {v : Fin 2 → ZMod N} (h : v 0 ≠ 0) : weierstrassTorsionCoeff N v 0 = 1 / 12 := by
  simp [weierstrassTorsionCoeff, h]

/-- At level `3` and label `(1, 0)`, the coefficient of `q₃` is `1`: the only divisor of `1` is
`d = 1 ≡ v₀`, which contributes `ζ ^ 0 = 1`. -/
example : weierstrassTorsionCoeff 3 ![1, 0] 1 = 1 := by
  have h1 : (1 : ZMod 3) ≠ -1 := by decide
  simp [weierstrassTorsionCoeff, h1]

/-- The same coefficient read off the `q`-expansion of width `3` of the modular form. -/
example (hv : (![1, 0] : Fin 2 → ZMod 3) ≠ 0) :
    (qExpansion 3 (weierstrassTorsionMF 3 hv)).coeff 1 = 1 := by
  have h1 : (1 : ZMod 3) ≠ -1 := by decide
  simpa [weierstrassTorsionCoeff, h1] using coeff_qExpansion_weierstrassTorsionMF 3 hv 1

/-- The `q`-expansion as a convergent series, at a concrete label. -/
example (τ : ℍ) :
    HasSum (fun r : ℕ ↦ weierstrassTorsionCoeff 4 ![2, 1] r * cexp (2 * π * I * τ / 4) ^ r)
      (weierstrassTorsion 4 ![2, 1] τ) := by
  have hv : (![2, 1] : Fin 2 → ZMod 4) ≠ 0 := by decide
  simpa using hasSum_weierstrassTorsion_qExpansion 4 hv τ

end WLight
