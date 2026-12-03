/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.LevelNAlgebra
public import MathlibExt.NumberTheory.ModularForms.OldForms
import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.JExpansion

/-!
# `j(Nτ)` is invariant under `Γ₀(N)`

`WLight.jFunction_heckeDiagMatrix_smul_of_mem_Gamma0`: for `N > 0` and `γ ∈ Γ₀(N)`,
`j(N · γτ) = j(Nτ)` for every `τ` in the upper half-plane, where `j = E₄³ / Δ` is
`WLight.jFunction` and `τ ↦ Nτ` is the action of `ModularForm.heckeDiagMatrix N = !![N, 0; 0, 1]`.

For `γ = !![a, b; c, d]` with `c = N c'`, `N γτ = γ' (Nτ)` for
`γ' = !![a, b N; c', d] ∈ SL₂(ℤ)`, and `j` is invariant under `SL₂(ℤ)`
(`ModularCurve.E4_cube_div_discriminant_smul`).

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 19,
  Theorem 19.13 and its proof, p. 6.
* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), proof of Theorem 6.1,
  p. 88.
-/

@[expose] public section

open scoped MatrixGroups
open UpperHalfPlane

namespace WLight

/-- **`j(Nτ)` is invariant under `Γ₀(N)`.** Let `N > 0` and `γ ∈ Γ₀(N)`. Then for every `τ` in
the upper half-plane, `j(N · γτ) = j(Nτ)`, where `j = E₄³ / Δ` is `WLight.jFunction` and `Nτ` is
`ModularForm.heckeDiagMatrix N • τ`. -/
theorem jFunction_heckeDiagMatrix_smul_of_mem_Gamma0 (N : ℕ) [NeZero N] {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (τ : ℍ) :
    jFunction (ModularForm.heckeDiagMatrix N • (γ • τ)) =
      jFunction (ModularForm.heckeDiagMatrix N • τ) := by
  have hN : N ≠ 0 := NeZero.ne N
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  obtain ⟨c', hc'⟩ := hγ
  have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := γ.2
  rw [Matrix.det_fin_two] at hdet
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, γ 0 1 * N; c', γ 1 1], by
    rw [Matrix.det_fin_two_of]; rw [hc'] at hdet; linear_combination hdet⟩
  have key : ModularForm.heckeDiagMatrix N • (γ • τ) =
      γ' • (ModularForm.heckeDiagMatrix N • τ) := by
    ext
    rw [ModularForm.coe_heckeDiagMatrix_smul hN, coe_specialLinearGroup_apply,
      coe_specialLinearGroup_apply, ModularForm.coe_heckeDiagMatrix_smul hN]
    simp only [γ', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast, Int.cast_mul,
      Int.cast_natCast, Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_natCast]
    have hden : ((γ 1 0 : ℤ) : ℂ) * τ + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      simpa [denom] using denom_ne_zero γ τ
    rw [hc'] at hden ⊢
    push_cast at hden ⊢
    have hden' : (c' : ℂ) * (N * τ) + (γ 1 1 : ℂ) ≠ 0 := by
      convert hden using 1
      ring
    field_simp
  rw [key, jFunction_apply, jFunction_apply, ModularCurve.E4_cube_div_discriminant_smul]

end WLight
