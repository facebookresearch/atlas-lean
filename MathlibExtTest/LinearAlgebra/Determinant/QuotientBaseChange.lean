/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Determinant.QuotientBaseChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Integral endomorphisms reduced modulo two and three

Modulo (2), the diagonal endomorphism (2,3) of ℤ² reduces to diag(0,1):
it sends [1,1] to [0,1], has determinant zero, and differs from identity.
Modulo (3), the swap sends [1,0] to [0,1] and retains determinant −1≠1.
-/

@[expose] public section

noncomputable section
open Polynomial
namespace MathlibExtTest.QuotientBaseChange

abbrev S := Fin 2 → ℤ
def I : Ideal ℤ := Ideal.span ({(2 : ℤ)} : Set ℤ)
abbrev Base := ℤ ⧸ I
abbrev Quot := S ⧸ I.map (algebraMap ℤ S)

instance quotientFree : Module.Free Base Quot :=
  Module.Free.of_equiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).symm.toLinearEquiv

instance quotientFinite : Module.Finite Base Quot :=
  Module.Finite.equiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).symm.toLinearEquiv

def diagonal : S →ₗ[ℤ] S := Matrix.toLin' (Matrix.diagonal ![(2 : ℤ), 3])

theorem residue_two : Ideal.Quotient.mk I (2 : ℤ) = 0 := by
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr
  exact Ideal.subset_span (by simp)

theorem residue_odd (k : ℤ) : Ideal.Quotient.mk I (2 * k + 1) = 1 := by
  rw [map_add, map_mul, residue_two, map_one]
  simp

theorem diagonal_det : diagonal.det = 6 := by
  norm_num [diagonal, Fin.prod_univ_two]

theorem diagonal_charpoly :
    diagonal.charpoly = (X - C (2 : ℤ)) * (X - C (3 : ℤ)) := by
  simp [diagonal, Matrix.charpoly_diagonal, Fin.prod_univ_two]

example :
    diagonal.quotientBaseChange I
        (Ideal.Quotient.mk (I.map (algebraMap ℤ S)) ![(1 : ℤ), 1]) =
      Ideal.Quotient.mk (I.map (algebraMap ℤ S)) ![(0 : ℤ), 1] := by
  rw [LinearMap.quotientBaseChange_mk]
  have h : diagonal ![(1 : ℤ), 1] = ![(2 : ℤ), 3] := by
    ext i
    fin_cases i <;> norm_num [diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h]
  apply (Ideal.Quotient.eq (I := I.map (algebraMap ℤ S))).mpr
  have h2 : (2 : S) ∈ I.map (algebraMap ℤ S) :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp [I]))
  convert h2 using 1
  ext i
  fin_cases i <;> norm_num

theorem quotient_det : (diagonal.quotientBaseChange I).det = 0 := by
  rw [LinearMap.det_quotientBaseChange, diagonal_det]
  have h : Ideal.Quotient.mk I ((2 : ℤ) * 3) = 0 := by
    rw [map_mul, residue_two, zero_mul]
  simpa using h

example : diagonal.quotientBaseChange I ≠ LinearMap.id := by
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : ℤ) ∈ I := by rw [h]; trivial
    have hle : I ≤ RingHom.ker (algebraMap ℤ (ZMod 2)) := by
      apply Ideal.span_le.mpr
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      apply RingHom.mem_ker.mpr
      change (2 : ZMod 2) = 0
      decide
    have hm : (algebraMap ℤ (ZMod 2)) (1 : ℤ) = 0 :=
      RingHom.mem_ker.mp (hle h1)
    rw [map_one] at hm
    exact (show (1 : ZMod 2) ≠ 0 by decide) hm
  let : Nontrivial Base := Ideal.Quotient.nontrivial_iff.mpr hI
  intro h
  have hd := quotient_det
  rw [h, LinearMap.det_id] at hd
  exact one_ne_zero hd


private def modulusThree : Ideal ℤ := Ideal.span ({(3 : ℤ)} : Set ℤ)
private abbrev BaseThree := ℤ ⧸ modulusThree
private abbrev QuotThree := S ⧸ modulusThree.map (algebraMap ℤ S)

private instance quotientThreeFree : Module.Free BaseThree QuotThree :=
  Module.Free.of_equiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S modulusThree).symm.toLinearEquiv

private instance quotientThreeFinite : Module.Finite BaseThree QuotThree :=
  Module.Finite.equiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S modulusThree).symm.toLinearEquiv

private def swapIntegral : S →ₗ[ℤ] S := Matrix.toLin' !![0, 1; 1, 0]

private theorem modulusThree_le_ker :
    modulusThree ≤ RingHom.ker (algebraMap ℤ (ZMod 3)) := by
  apply Ideal.span_le.mpr
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  apply RingHom.mem_ker.mpr
  change (3 : ZMod 3) = 0
  decide

private theorem residueThree_neg_one_ne_one :
    (Ideal.Quotient.mk modulusThree (-1 : ℤ) : BaseThree) ≠ 1 := by
  intro h
  have heq : Ideal.Quotient.mk modulusThree (-1 : ℤ) =
      Ideal.Quotient.mk modulusThree (1 : ℤ) := by
    simpa only [map_one] using h
  have hmem := (Ideal.Quotient.eq (I := modulusThree)).mp heq
  have hkill := RingHom.mem_ker.mp (modulusThree_le_ker hmem)
  rw [map_sub, map_neg, map_one] at hkill
  exact (show ((-1 : ZMod 3) - 1) ≠ 0 by decide) hkill

example :
    swapIntegral.quotientBaseChange modulusThree
        (Ideal.Quotient.mk (modulusThree.map (algebraMap ℤ S)) ![(1 : ℤ), 0]) =
      Ideal.Quotient.mk (modulusThree.map (algebraMap ℤ S)) ![(0 : ℤ), 1] ∧
    (swapIntegral.quotientBaseChange modulusThree).det =
      Ideal.Quotient.mk modulusThree (-1 : ℤ) ∧
    (swapIntegral.quotientBaseChange modulusThree).det ≠ 1 := by
  have hact : swapIntegral ![(1 : ℤ), 0] = ![(0 : ℤ), 1] := by
    ext i
    fin_cases i <;> norm_num [swapIntegral, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdet : swapIntegral.det = (-1 : ℤ) := by
    norm_num [swapIntegral, Matrix.det_fin_two]
  have hquot : (swapIntegral.quotientBaseChange modulusThree).det =
      Ideal.Quotient.mk modulusThree (-1 : ℤ) := by
    rw [LinearMap.det_quotientBaseChange, hdet]
  refine ⟨?_, hquot, ?_⟩
  · rw [LinearMap.quotientBaseChange_mk, hact]
  · rw [hquot]
    exact residueThree_neg_one_ne_one

end MathlibExtTest.QuotientBaseChange
