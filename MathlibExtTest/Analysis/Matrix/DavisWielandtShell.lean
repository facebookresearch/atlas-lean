/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.DavisWielandtShell
import MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorff
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

open Matrix MetaMathlibExt
open scoped InnerProductSpace ComplexConjugate

namespace MathlibExtTest.Analysis.Matrix.DavisWielandtShell

-- A principal compression cannot enlarge the ordinary numerical range: pad the witness by zero.
private lemma compression {n : ℕ} (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    numericalRange (U.submatrix Fin.castSucc Fin.castSucc) ⊆ numericalRange U := by
  rintro z ⟨x, hx, rfl⟩
  let y := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℂ) x.ofLp 0)
  refine ⟨y, ?_, ?_⟩
  · have e := EuclideanSpace.norm_sq_eq y
    rw [Fin.sum_univ_castSucc] at e
    simp only [y, Fin.snoc_castSucc, Fin.snoc_last, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, ← EuclideanSpace.norm_sq_eq, hx, one_pow] at e
    nlinarith [norm_nonneg y]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    let v := Fin.snoc (α := fun _ ↦ ℂ) x.ofLp 0
    change _ = ∑ i, ((∑ j, U i j * v j) * star (v i))
    dsimp only [v]
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_last, star_zero, mul_zero, add_zero,
      Fin.snoc_castSucc]
    apply Finset.sum_congr rfl; intro i _; rw [Fin.sum_univ_castSucc]; simp; exact Or.inl rfl

private lemma hull_le_range {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    convexHull ℝ (spectrum ℂ A) ⊆ numericalRange A := by
  let T := toEuclideanCLM (𝕜 := ℂ) A
  let W := MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted.numericalRange
    (ContinuousLinearMap.adjoint T)
  have eq : numericalRange A = W := by
    ext z; change (∃ x, ‖x‖ = 1 ∧ z = inner ℂ x (T x)) ↔
      ∃ x, ‖x‖ = 1 ∧ inner ℂ (ContinuousLinearMap.adjoint T x) x = z
    simp only [ContinuousLinearMap.adjoint_inner_left, eq_comm]
  have hconv :=
    MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted.toeplitz_hausdorff_general
      (ContinuousLinearMap.adjoint T)
  apply convexHull_min _ (eq ▸ hconv)
  intro z hz
  have h : z ∈ spectrum ℂ (A.toEuclideanLin) := by
    simpa only [toEuclideanLin_eq_toLin_orthonormal, spectrum_toLin] using hz
  obtain ⟨v, hv, nv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr h).exists_hasEigenvector
  let x := ((‖v‖ : ℂ)⁻¹) • v
  have hx : ‖x‖ = 1 := norm_smul_inv_norm nv
  refine ⟨x, hx, ?_⟩
  have he : A.toEuclideanLin x = z • x := by
    simp only [x, map_smul, Module.End.mem_eigenspace_iff.mp hv, smul_comm z]
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]; simp

-- Two disjoint three-cycles. Removing the sixth row and column truncates the second cycle to
-- a nonnormal nilpotent block without changing the triangular numerical range of the first.
private def cycle : Equiv.Perm (Fin 6) where
  toFun := ![1, 2, 0, 4, 5, 3]
  invFun := ![2, 0, 1, 5, 3, 4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private noncomputable abbrev U := cycle.permMatrix ℂ
private noncomputable abbrev A := U.submatrix Fin.castSucc Fin.castSucc

private lemma normal_cycle : IsStarNormal U := by
  rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose, conjTranspose_permMatrix]
  change (cycle⁻¹).permMatrix ℂ * cycle.permMatrix ℂ = cycle.permMatrix ℂ * (cycle⁻¹).permMatrix ℂ
  simp only [← permMatrix_mul, inv_mul_cancel, mul_inv_cancel]

private lemma retained_spectrum : spectrum ℂ U ⊆ spectrum ℂ A := by
  intro z hz
  have unit : U ^ 3 = 1 := by
    change cycle.permMatrix ℂ ^ 3 = 1
    rw [pow_succ, pow_two, ← permMatrix_mul, ← permMatrix_mul,
      show cycle * (cycle * cycle) = 1 by decide, permMatrix_one]
  have cube := spectrum.pow_mem_pow U 3 hz; rw [unit] at cube
  have eq : z ^ 3 = 1 := by simpa using cube
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  let v : Fin 5 → ℂ := ![1, z, z ^ 2, 0, 0]
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ ?_⟩
  · change A *ᵥ v = z • v
    ext i; fin_cases i <;> norm_num [A, U, PEquiv.toMatrix_apply, cycle, mulVec, dotProduct,
      Fin.sum_univ_succ, v, sq]; linear_combination -eq
  · simpa [v] using congrFun h 0

example : numericalRange A = convexHull ℝ (spectrum ℂ A) ∧ ¬ IsStarNormal A ∧
    davisWielandtShell A ≠ convexHull ℝ ((fun z : ℂ ↦ (z, ‖z‖ ^ 2)) '' spectrum ℂ A) := by
  have hn : ¬ IsStarNormal A := by
    intro h
    have e := congrFun (congrFun h.star_comm_self.eq 3) 3
    norm_num [A, U, star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_succ,
      PEquiv.toMatrix_apply, cycle] at e
  refine ⟨Set.Subset.antisymm ?_ (hull_le_range A), hn,
    fun he ↦ hn ((davisWielandtShell_eq_convexHull_iff A).mp he)⟩
  have full := (davisWielandtShell_eq_convexHull_iff U).mpr normal_cycle
  have first := congrArg (fun s : Set (ℂ × ℝ) ↦ Prod.fst '' s) full
  rw [fst_image_davisWielandtShell] at first
  have push := (LinearMap.fst ℝ ℂ ℝ).image_convexHull
    ((fun z : ℂ ↦ (z, ‖z‖ ^ 2)) '' spectrum ℂ U)
  change Prod.fst '' _ = _ at push
  have e : numericalRange U = convexHull ℝ (spectrum ℂ U) := by
    rw [first, push]; simp [Set.image_image]
  exact (compression U).trans (e ▸ convexHull_mono retained_spectrum)

end MathlibExtTest.Analysis.Matrix.DavisWielandtShell
