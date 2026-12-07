/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpectralProjectors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for spectral projectors of a square matrix

A matrix with eigenvalues 2 and 3, a size-two Jordan block at 3, and a nonidentity
Jordan change of basis tests the projector identities, uniqueness, Jordan masks,
simple-root normalization, and least positive nilpotency exponents.

Source: Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM,
2011, §1.8.2, equations (1.16)–(1.19) and the uniqueness remark after (1.18).
-/

public section

namespace MathlibExtTest.Analysis.SpectralProjectors

open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted (jordanBlock)

private def A : Matrix (Fin 3) (Fin 3) ℂ := !![2, 0, 0; 0, 3, 2; 0, 0, 3]

private def X : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 2, 1]

private def s : Fin 2 → ℕ := ![1, 2]

private def ρ : Fin 2 → ℂ := ![2, 3]

private def e : (Σ j, Fin (s j)) ≃ Fin 3 where
  toFun q := if q.1 = 0 then 0 else if q.2.val = 0 then 1 else 2
  invFun r := (![⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩] :
    Fin 3 → (Σ j, Fin (s j))) r
  left_inv := by
    rintro ⟨j, r⟩
    fin_cases j
    · change Fin 1 at r
      fin_cases r
      rfl
    · change Fin 2 at r
      fin_cases r <;> rfl
  right_inv := by
    intro r
    fin_cases r <;> rfl

private theorem X_unit : IsUnit X := by
  rw [Matrix.isUnit_iff_isUnit_det]
  norm_num [X, Matrix.det_diagonal, Fin.prod_univ_succ]

private theorem X_inv : X⁻¹ = Matrix.diagonal ![(1 : ℂ), 1 / 2, 1] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal]

private theorem jordan_form :
    A = X * Matrix.reindex e e (Matrix.blockDiagonal' (fun j ↦ jordanBlock (s j) (ρ j))) *
      X⁻¹ := by
  rw [X_inv, X]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [A, Matrix.reindex_apply, Matrix.blockDiagonal', jordanBlock, e, s, ρ]

private theorem roots_A : A.charpoly.roots = {2, 3, 3} := by
  have hu : A.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  rw [Matrix.charpoly_of_isUpperTriangular A hu]
  simp [A, Fin.prod_univ_succ, Polynomial.roots_mul, Polynomial.X_sub_C_ne_zero]
  exact Multiset.cons_swap _ _ _

open scoped Classical in
private noncomputable def i₂ : A.charpoly.roots.toFinset := ⟨2, by rw [roots_A]; simp⟩

open scoped Classical in
private noncomputable def i₃ : A.charpoly.roots.toFinset := ⟨3, by rw [roots_A]; simp⟩

open scoped Classical in
example :
    ∃ P : A.charpoly.roots.toFinset → Matrix (Fin 3) (Fin 3) ℂ,
      P i₂ = Matrix.diagonal ![1, 0, 0] ∧
      P i₃ = Matrix.diagonal ![0, 1, 1] ∧
      LinearMap.range (Matrix.toLinAlgEquiv' (P i₂)) =
        Module.End.genEigenspace (Matrix.toLinAlgEquiv' A) 2 1 ∧
      LinearMap.range (Matrix.toLinAlgEquiv' (P i₃)) =
        Module.End.genEigenspace (Matrix.toLinAlgEquiv' A) 3 2 ∧
      (∀ i, P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧
      (∑ i, P i) = 1 ∧
      (∀ Q : A.charpoly.roots.toFinset → Matrix (Fin 3) (Fin 3) ℂ,
        (∀ i, LinearMap.range (Matrix.toLinAlgEquiv' (Q i)) =
          LinearMap.range (Matrix.toLinAlgEquiv' (P i)) ∧ Q i * Q i = Q i) →
        (∀ i j, i ≠ j → Q i * Q j = 0) → (∑ i, Q i) = 1 → Q = P) ∧
      (∃ u w : Fin 3 → ℂ,
        A.mulVec u = (2 : ℂ) • u ∧
        Matrix.vecMul (fun j ↦ star (w j)) A = (2 : ℂ) • (fun j ↦ star (w j)) ∧
        dotProduct (fun j ↦ star (w j)) u = 1) ∧
      P i₂ = Matrix.vecMulVec ![1, 0, 0] ![1, 0, 0] ∧
      IsLeast {k : ℕ | 0 < k ∧ ((A - (3 : ℂ) • 1) * P i₃) ^ k = 0} 2 ∧
      (A - (3 : ℂ) • 1) * P i₃ ≠ 0 := by
  classical
  obtain ⟨h, hE, hr, hz, hsum, huniq, hJ, hsimple, hnil⟩ :=
    MathlibExt.Analysis.SpectralProjectors.spectral_projectors A
  let P : A.charpoly.roots.toFinset → Matrix (Fin 3) (Fin 3) ℂ := fun i ↦
    Matrix.toLinAlgEquiv'.symm
      (MathlibExt.LinearAlgebra.SpectralProjectors.projector
        (Matrix.toLinAlgEquiv' A) (fun j : A.charpoly.roots.toFinset ↦ (j : ℂ)) h i)
  have hs : ∀ j, 0 < s j := by intro j; fin_cases j <;> decide
  have hj₂ := hJ 2 s ρ X e hs X_unit jordan_form i₂
  have hj₃ := hJ 2 s ρ X e hs X_unit jordan_form i₃
  change _ ∧ P i₂ = _ at hj₂
  change _ ∧ P i₃ = _ at hj₃
  have hi₂ : Module.End.maxGenEigenspaceIndex (Matrix.toLinAlgEquiv' A) 2 = 1 := by
    simpa [s, ρ, i₂, Finset.univ_fin2] using hj₂.1
  have hi₃ : Module.End.maxGenEigenspaceIndex (Matrix.toLinAlgEquiv' A) 3 = 2 := by
    simpa [s, ρ, i₃, Finset.univ_fin2] using hj₃.1
  have hp₂ : P i₂ = Matrix.diagonal ![1, 0, 0] := by
    rw [hj₂.2, X_inv, X]
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal, e, ρ, i₂]
  have hp₃ : P i₃ = Matrix.diagonal ![0, 1, 1] := by
    rw [hj₃.2, X_inv, X]
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal, e, ρ, i₃]
  have hc : A.charpoly.roots.count (i₂ : ℂ) = 1 := by
    change A.charpoly.roots.count (2 : ℂ) = 1
    rw [roots_A]
    norm_num
  have hn₂ := hsimple i₂ hc
  have hd : IsLeast {k : ℕ | 0 < k ∧ ((A - (3 : ℂ) • 1) * P i₃) ^ k = 0} 2 := by
    simpa only [i₃, hi₃, P] using hnil i₃
  refine ⟨P, hp₂, hp₃, ?_, ?_, fun i ↦ (hr i).2, hz, hsum, ?_, ?_, ?_, hd, ?_⟩
  · rw [(hr i₂).1]
    simpa [i₂, hi₂] using hE i₂
  · rw [(hr i₃).1]
    simpa [i₃, hi₃] using hE i₃
  · intro Q hQ hzero hsumQ
    apply huniq Q _ hzero hsumQ
    intro i
    exact ⟨(hQ i).1.trans (hr i).1, (hQ i).2⟩
  · simpa only [i₂] using hn₂.1
  · have hstar : (fun j : Fin 3 ↦ star (![(1 : ℂ), 0, 0] j)) = ![1, 0, 0] := by
      ext j
      fin_cases j <;> norm_num
    have hn : A.mulVec ![1, 0, 0] = (2 : ℂ) • ![1, 0, 0] ∧
        Matrix.vecMul (fun j ↦ star (![(1 : ℂ), 0, 0] j)) A =
          (2 : ℂ) • (fun j ↦ star (![(1 : ℂ), 0, 0] j)) ∧
        dotProduct (fun j ↦ star (![(1 : ℂ), 0, 0] j)) ![1, 0, 0] = 1 := by
      rw [hstar]
      constructor
      · ext j
        fin_cases j <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      · constructor
        · ext j
          fin_cases j <;> norm_num [A, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
        · norm_num [dotProduct, Fin.sum_univ_succ]
    simpa only [P, hstar] using hn₂.2 ![1, 0, 0] ![1, 0, 0] hn
  · intro hzero
    have hk : 2 ≤ 1 := hd.2 ⟨by decide, by simpa only [pow_one] using hzero⟩
    exact (by decide : ¬ 2 ≤ 1) hk

-- On the size-two Jordan block, both same-eigenvalue products recover the nonzero shift.
-- The distinct-eigenvalue products still vanish.
open scoped Classical in
example :
    ∃ P : A.charpoly.roots.toFinset → Matrix (Fin 3) (Fin 3) ℂ,
      let D := fun i ↦ (A - (i : ℂ) • 1) * P i
      A = (∑ i, ((i : ℂ) • P i + D i)) ∧
      P i₃ = Matrix.diagonal ![0, 1, 1] ∧
      D i₃ = !![0, 0, 0; 0, 0, 2; 0, 0, 0] ∧
      P i₃ * D i₃ = D i₃ ∧ D i₃ * P i₃ = D i₃ ∧
      P i₂ * D i₃ = 0 ∧ D i₃ * P i₂ = 0 ∧
      A ^ 0 * P i₃ = ((3 : ℂ) • 1 + D i₃) ^ 0 * P i₃ ∧
      A ^ 2 * P i₃ = ((3 : ℂ) • 1 + D i₃) ^ 2 * P i₃ := by
  classical
  obtain ⟨h, _, hsum, hcross, _, hpow⟩ :=
    MathlibExt.Analysis.SpectralProjectors.spectral_decomposition A
  let P : A.charpoly.roots.toFinset → Matrix (Fin 3) (Fin 3) ℂ := fun i ↦
    Matrix.toLinAlgEquiv'.symm
      (MathlibExt.LinearAlgebra.SpectralProjectors.projector
        (Matrix.toLinAlgEquiv' A) (fun j : A.charpoly.roots.toFinset ↦ (j : ℂ)) h i)
  let D : A.charpoly.roots.toFinset → Matrix (Fin 3) (Fin 3) ℂ := fun i ↦
    (A - (i : ℂ) • 1) * P i
  obtain ⟨_, _, _, _, _, _, hJ, _, _⟩ :=
    MathlibExt.Analysis.SpectralProjectors.spectral_projectors A
  have hs : ∀ j, 0 < s j := by intro j; fin_cases j <;> decide
  have hj₃ := hJ 2 s ρ X e hs X_unit jordan_form i₃
  change _ ∧ P i₃ = _ at hj₃
  have hp₃ : P i₃ = Matrix.diagonal ![0, 1, 1] := by
    rw [hj₃.2, X_inv, X]
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal, e, ρ, i₃]
  have hd₃ : D i₃ = !![0, 0, 0; 0, 0, 2; 0, 0, 0] := by
    change (A - (3 : ℂ) • 1) * P i₃ = _
    rw [hp₃]
    ext a b
    rw [Matrix.mul_diagonal]
    fin_cases a <;> fin_cases b <;>
      norm_num [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hne : i₂ ≠ i₃ := by
    intro he
    have hv := congrArg Subtype.val he
    change (2 : ℂ) = 3 at hv
    norm_num at hv
  have hsame := hcross i₃ i₃
  have hmix := hcross i₂ i₃
  simp only [if_pos rfl] at hsame
  rw [if_neg hne] at hmix
  exact ⟨P, hsum, hp₃, hd₃, hsame.1, hsame.2, hmix.1, hmix.2, (hpow i₃ 0).2, (hpow i₃ 2).2⟩

end MathlibExtTest.Analysis.SpectralProjectors
