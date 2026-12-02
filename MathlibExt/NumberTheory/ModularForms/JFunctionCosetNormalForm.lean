/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.Gamma0Cosets
public import MathlibExt.NumberTheory.ModularForms.LevelNAlgebra
public import MathlibExt.NumberTheory.ModularForms.OldForms
public import MathlibExt.NumberTheory.ModularForms.HeckeOperator
import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.JExpansion

/-!
# The conjugates of `j(Nτ)` in normal form

`WLight.exists_jFunction_heckeDiagMatrix_smul_eq`: for `N > 0` and `γ ∈ SL₂(ℤ)`, let
`!![a, b; 0, d]` be the matrix in `C_N` corresponding to the right coset `Γ₀(N) γ` under
`WLight.gamma0RightCosetsEquiv`. Then `j(Nγτ) = j((aτ + b)/d)` for every `τ` in the upper
half-plane, with `a d = N` and `a, d > 0`.

By `WLight.exists_mul_eq_gamma0RightCosetsEquiv`, `!![N, 0; 0, 1] γ = δ !![a, b; 0, d]` for some
`δ ∈ SL₂(ℤ)`, so `Nγτ = δ((aτ + b)/d)`, and `j` is invariant under `SL₂(ℤ)`
(`ModularCurve.E4_cube_div_discriminant_smul`).

## References

* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), proof of Theorem 6.1,
  p. 89, after (12), for the identity `j(Nγz) = j((az + b)/d)` with integers `a, b, d` and
  `ad = N` (cited as stated).
* A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 19, proof
  of Theorem 19.14 and Definition 19.15, pp. 6–7, for indexing the conjugates `j(Nγᵢτ)` of
  `j(Nτ)` by right coset representatives `γᵢ` of `Γ₀(N)` in `SL₂(ℤ)`.
-/

@[expose] public section

open scoped MatrixGroups
open UpperHalfPlane

namespace WLight

/-- The upper-triangular matrix `!![a, b; 0, d]`, `a, d > 0`, sends `τ` to `(aτ + b)/d`. -/
private theorem coe_upperTriangularGL_smul {a b d : ℝ} (ha : 0 < a) (hd : 0 < d) (τ : ℍ) :
    ((ModularForm.upperTriangularGL a b d (mul_pos ha hd).ne' • τ : ℍ) : ℂ) =
      (a * τ + b) / d := by
  have hdet : 0 < (Matrix.GeneralLinearGroup.det
      (ModularForm.upperTriangularGL a b d (mul_pos ha hd).ne') : ℝ) := by
    simp [ModularForm.upperTriangularGL, Matrix.GeneralLinearGroup.mkOfDetNeZero,
      Matrix.det_fin_two_of, mul_pos ha hd]
  rw [coe_smul_of_det_pos hdet]
  simp [num, denom, ModularForm.upperTriangularGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- **The conjugates of `j(Nτ)` in normal form.** Let `N > 0` and `γ ∈ SL₂(ℤ)`, and let
`!![a, b; 0, d]` be the matrix in `C_N` corresponding to the right coset `Γ₀(N) γ` under
`WLight.gamma0RightCosetsEquiv`. Then `a, d > 0`, `a d = N`, and for every `τ` in the upper
half-plane

`j(N γτ) = j((aτ + b)/d)`,

where `j = E₄³/Δ` is `WLight.jFunction`, `Nτ` is `ModularForm.heckeDiagMatrix N • τ` and
`(aτ + b)/d` is `ModularForm.upperTriangularGL a b d _ • τ`.

Source: J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), proof of
Theorem 6.1, p. 89, after (12) ("`j(Nγz) = j((az + b)/d)` for some integers `a, b, d` with
`ad = N`"), cited as stated. -/
theorem exists_jFunction_heckeDiagMatrix_smul_eq (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    ∃ a b d : ℤ, ∃ (ha : 0 < (a : ℝ)) (hd : 0 < (d : ℝ)),
      (gamma0RightCosetsEquiv N (Quotient.mk _ γ) : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; 0, d] ∧
      a * d = N ∧ ∀ τ : ℍ,
        jFunction (ModularForm.heckeDiagMatrix N • (γ • τ)) =
          jFunction (ModularForm.upperTriangularGL a b d (mul_pos ha hd).ne' • τ) := by
  have hN : N ≠ 0 := NeZero.ne N
  obtain ⟨δ, hδ⟩ := exists_mul_eq_gamma0RightCosetsEquiv N γ
  set M := gamma0RightCosetsEquiv N (Quotient.mk _ γ) with hM
  obtain ⟨h10, ha, -, hbd, had, -⟩ := mem_modularPolynomialReps.mp M.2
  have hd : 0 < (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    rcases lt_or_ge 0 ((M : Matrix (Fin 2) (Fin 2) ℤ) 1 1) with h | h
    · exact h
    · have hNpos : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
      nlinarith
  refine ⟨M.1 0 0, M.1 0 1, M.1 1 1, by exact_mod_cast ha, by exact_mod_cast hd, ?_, had, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h10]
  intro τ
  have e : ∀ i j, (!![(N : ℤ), 0; 0, 1] * (γ : Matrix (Fin 2) (Fin 2) ℤ)) i j =
      ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (M : Matrix (Fin 2) (Fin 2) ℤ)) i j := fun i j => by
    rw [hδ]
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    h10] at e00 e01 e10 e11
  have ha' : (0 : ℝ) < (M.1 0 0 : ℤ) := by exact_mod_cast ha
  have hd' : (0 : ℝ) < (M.1 1 1 : ℤ) := by exact_mod_cast hd
  set z := ModularForm.upperTriangularGL (M.1 0 0) (M.1 0 1) (M.1 1 1) (mul_pos ha' hd').ne' • τ
    with hz_def
  have hz : (z : ℂ) = ((M.1 0 0 : ℤ) * τ + (M.1 0 1 : ℤ)) / (M.1 1 1 : ℤ) := by
    rw [hz_def, coe_upperTriangularGL_smul ha' hd']
    push_cast
    rfl
  have key : ModularForm.heckeDiagMatrix N • (γ • τ) = δ • z := by
    ext
    rw [ModularForm.coe_heckeDiagMatrix_smul hN, coe_specialLinearGroup_apply,
      coe_specialLinearGroup_apply]
    have hden : ((γ 1 0 : ℤ) : ℂ) * τ + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      simpa [denom] using denom_ne_zero γ τ
    have hden2 : ((δ 1 0 : ℤ) : ℂ) * z + ((δ 1 1 : ℤ) : ℂ) ≠ 0 := by
      simpa [denom] using denom_ne_zero δ z
    have hdC : ((M.1 1 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [hz] at hden2 ⊢
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    have c00 := congrArg (Int.cast : ℤ → ℂ) e00
    have c01 := congrArg (Int.cast : ℤ → ℂ) e01
    have c10 := congrArg (Int.cast : ℤ → ℂ) e10
    have c11 := congrArg (Int.cast : ℤ → ℂ) e11
    push_cast at c00 c01 c10 c11
    have hD : ((γ 1 0 : ℤ) : ℂ) * τ + ((γ 1 1 : ℤ) : ℂ) =
        ((δ 1 0 : ℤ) : ℂ) * (((M.1 0 0 : ℤ) : ℂ) * τ + ((M.1 0 1 : ℤ) : ℂ)) +
          ((δ 1 1 : ℤ) : ℂ) * ((M.1 1 1 : ℤ) : ℂ) := by
      linear_combination (τ : ℂ) * c10 + c11
    have hU : (N : ℂ) * (((γ 0 0 : ℤ) : ℂ) * τ + ((γ 0 1 : ℤ) : ℂ)) =
        ((δ 0 0 : ℤ) : ℂ) * (((M.1 0 0 : ℤ) : ℂ) * τ + ((M.1 0 1 : ℤ) : ℂ)) +
          ((δ 0 1 : ℤ) : ℂ) * ((M.1 1 1 : ℤ) : ℂ) := by
      linear_combination (τ : ℂ) * c00 + c01
    rw [hD] at hden
    rw [← mul_div_assoc, hU, hD]
    field_simp
  rw [key, jFunction_apply, jFunction_apply, ModularCurve.E4_cube_div_discriminant_smul]

end WLight
