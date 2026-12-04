/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.Padics.Complex
import MathlibExt.LinearAlgebra.Matrix.NonarchimedeanPerronFrobenius

/-! Concrete clients of the nonarchimedean Perron–Frobenius theorem over the 3-adics. -/

set_option linter.privateModule false

open Filter Matrix Topology

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private noncomputable def nearOneMatrix : Matrix (Fin 2) (Fin 2) ℚ_[3] :=
  !![4, 1; 1, 4]

private theorem five_eigenvalue :
    Module.End.HasEigenvalue (nearOneMatrix.map (algebraMap ℚ_[3] ℂ_[3])).mulVecLin 5 := by
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := fun _ => 1)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · ext i
    fin_cases i <;>
      norm_num [nearOneMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, map_ofNat]
  · intro h
    have := congrFun h (0 : Fin 2)
    simp at this

/-- The eigenvalue 5 is simple and within radius `1 / 3` of 2. It has an eigenvector within
that radius of the all-ones vector, and the normalized powers converge to its eigenspace projection. -/
private theorem nearOneMatrix_limit :
    Module.End.HasEigenvalue nearOneMatrix.mulVecLin 5 ∧
    nearOneMatrix.charpoly.rootMultiplicity 5 = 1 ∧
    ‖(5 : ℚ_[3]) - 2‖ ≤ (3 : ℝ)⁻¹ ∧
    (∃ x : Fin 2 → ℚ_[3], Module.End.HasEigenvector nearOneMatrix.mulVecLin 5 x ∧
      ∀ i, ‖x i - 1‖ ≤ (3 : ℝ)⁻¹) ∧
    ∃ P : Matrix (Fin 2) (Fin 2) ℚ_[3],
      Tendsto (fun k : ℕ => ((5 : ℚ_[3])⁻¹ • nearOneMatrix) ^ k) atTop (𝓝 P) ∧
      P * P = P ∧
      LinearMap.range P.mulVecLin = Module.End.eigenspace nearOneMatrix.mulVecLin 5 := by
  have h2 : ‖(2 : ℚ_[3])‖ = 1 :=
    (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).2 (by decide)
  have h3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := Padic.norm_p
  have hδ : 0 ≤ (3 : ℝ)⁻¹ := by norm_num
  have hsmall : (3 : ℝ)⁻¹ < ‖(Fintype.card (Fin 2) : ℚ_[3])‖ ^ 2 := by
    rw [Fintype.card_fin]
    change (3 : ℝ)⁻¹ < ‖(2 : ℚ_[3])‖ ^ 2
    rw [h2]
    norm_num
  have hA : ∀ i j, ‖nearOneMatrix i j - 1‖ ≤ (3 : ℝ)⁻¹ := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [nearOneMatrix, h3]
  obtain ⟨lam, hev, hsimple, hdom, hnorm, hcenter, ⟨x, hx, hclose⟩, P, hlim, hPP, hrange⟩ :=
    Matrix.nonarchimedean_perron_frobenius nearOneMatrix hδ hsmall hA
  have hl : lam = 5 := by
    by_contra hne
    have hm : (5 : ℂ_[3]) ≠ algebraMap ℚ_[3] ℂ_[3] lam := by
      rw [← map_ofNat (algebraMap ℚ_[3] ℂ_[3])]
      exact fun h => hne ((algebraMap ℚ_[3] ℂ_[3]).injective h.symm)
    have hlt := hdom (L := ℂ_[3]) five_eigenvalue hm
    have hnorm5 : ‖(5 : ℂ_[3])‖ = 1 := by
      rw [← map_ofNat (algebraMap ℚ_[3] ℂ_[3]), norm_algebraMap']
      exact (Padic.norm_natCast_eq_one_iff (p := 3) (n := 5)).2 (by decide)
    change ‖lam‖ = ‖(2 : ℚ_[3])‖ at hnorm
    rw [hnorm5, hnorm, h2] at hlt
    exact (lt_irrefl 1) hlt
  subst lam
  change ∀ i, ‖x i - 1‖ ≤ (3 : ℝ)⁻¹ / ‖(2 : ℚ_[3])‖ at hclose
  change ‖(5 : ℚ_[3]) - 2‖ ≤ (3 : ℝ)⁻¹ / ‖(2 : ℚ_[3])‖ at hcenter
  rw [h2, div_one] at hcenter hclose
  exact ⟨hev, hsimple, hcenter, ⟨x, hx, hclose⟩, P, hlim, hPP, hrange⟩

private noncomputable def equalNormMatrix : Matrix (Fin 2) (Fin 2) ℚ_[3] :=
  !![1, 0; 0, -1]

/-- The diagonal matrix with entries 1 and −1 meets the entrywise bound at radius 1,
where the strict radius inequality fails, and has no strictly dominant eigenvalue of norm 1. -/
private theorem equalNormMatrix_control :
    (∀ i j, ‖equalNormMatrix i j - 1‖ ≤ 1) ∧
    ¬ 1 < ‖(2 : ℚ_[3])‖ ^ (2 : ℕ) ∧
    ¬ ∃ lam : ℚ_[3], ‖lam‖ = 1 ∧
      ∀ mu : ℚ_[3], Module.End.HasEigenvalue equalNormMatrix.mulVecLin mu →
        mu ≠ lam → ‖mu‖ < ‖lam‖ := by
  have h2 : ‖(2 : ℚ_[3])‖ = 1 :=
    (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).2 (by decide)
  refine ⟨?_, by rw [h2, one_pow]; exact lt_irrefl _, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [equalNormMatrix]
    rw [h2]
  · have hpos : Module.End.HasEigenvalue equalNormMatrix.mulVecLin 1 := by
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, 0])
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · ext i
        fin_cases i <;> simp [equalNormMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · intro h
        have := congrFun h (0 : Fin 2)
        simp at this
    have hneg : Module.End.HasEigenvalue equalNormMatrix.mulVecLin (-1) := by
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := ![0, 1])
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · ext i
        fin_cases i <;> simp [equalNormMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · intro h
        have := congrFun h (1 : Fin 2)
        simp at this
    rintro ⟨lam, hlam, hdom⟩
    by_cases h : (1 : ℚ_[3]) = lam
    · subst lam
      have hlt := hdom (-1) hneg (by norm_num)
      simp at hlt
    · have hlt := hdom 1 hpos h
      simp [hlam] at hlt

/-- The all-ones matrix indexed by `Bool` has a simple eigenvalue within radius zero of 2. -/
private theorem boolMatrix_simple :
    let A : Matrix Bool Bool ℚ_[3] := fun _ _ => 1
    Module.End.HasEigenvalue A.mulVecLin 2 ∧ A.charpoly.rootMultiplicity 2 = 1 := by
  let A : Matrix Bool Bool ℚ_[3] := fun _ _ => 1
  have h2 : ‖(2 : ℚ_[3])‖ = 1 :=
    (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).2 (by decide)
  have hsmall : (0 : ℝ) < ‖(Fintype.card Bool : ℚ_[3])‖ ^ 2 := by
    rw [Fintype.card_bool]
    change 0 < ‖(2 : ℚ_[3])‖ ^ 2
    simp [h2]
  obtain ⟨lam, heigen, hsimple, _, _, hclose, _⟩ :=
    Matrix.nonarchimedean_perron_frobenius A (le_refl 0) hsmall (by simp [A])
  have hzero : ‖lam - 2‖ = 0 := by
    rw [Fintype.card_bool, zero_div] at hclose
    exact le_antisymm hclose (norm_nonneg _)
  have heq : lam = 2 := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact heq ▸ ⟨heigen, hsimple⟩
