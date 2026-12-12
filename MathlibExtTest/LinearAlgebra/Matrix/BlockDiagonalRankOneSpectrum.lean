/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BlockDiagonalRankOneSpectrum
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for a rank-one update of a block diagonal matrix

A defective Jordan block and a scalar block share the root `1`. Their coupled update retains
one copy, whereas the independent diagonal updates retain none. Two unequal singleton blocks
illustrate the loss of unilateral roots and what happens if either update misses its block.
-/

namespace BlockRankExamples

open Matrix Polynomial

private def jordan : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
private def scalarOne : Matrix (Fin 1) (Fin 1) ℚ := !![1]
private def x : Fin 2 ⊕ Fin 1 → ℚ := Sum.elim ![0, 1] ![1]
private def y : Fin 2 ⊕ Fin 1 → ℚ := Sum.elim ![1, 0] ![1]
private def coupled := fromBlocks jordan 0 0 scalarOne + vecMulVec x y
private def leftBlock := jordan + vecMulVec (x ∘ Sum.inl) (y ∘ Sum.inl)
private def rightBlock := scalarOne + vecMulVec (x ∘ Sum.inr) (y ∘ Sum.inr)

example : jordan - 1 ≠ 0 ∧ (jordan - 1) ^ 2 = 0 := by decide +kernel

private lemma coupled_charpoly : coupled.charpoly = (X - 1) * (X ^ 2 - 3 * X + 1) := by
  have h : reindex finSumFinEquiv finSumFinEquiv coupled = !![1, 1, 0; 1, 1, 1; 1, 0, 2] := by
    decide +kernel
  rw [← charpoly_reindex finSumFinEquiv coupled, h, charpoly, det_fin_three]
  norm_num [charmatrix_apply, diagonal_apply, C_ofNat]
  ring

private lemma block_charpolys : jordan.charpoly = (X - 1) ^ 2 ∧ scalarOne.charpoly = X - 1 ∧
    leftBlock.charpoly = X * (X - 2) ∧ rightBlock.charpoly = X - 2 := by
  have h : leftBlock = !![1, 1; 1, 1] ∧ rightBlock = !![2] := by decide +kernel
  rw [h.1, h.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [jordan, scalarOne, charpoly, det_fin_one, det_fin_two, charmatrix_apply,
      diagonal_apply, C_ofNat] <;> ring

-- Recover the same cubic from the public theorem and the four small determinants.
example : coupled.charpoly = (X - 1) * (X ^ 2 - 3 * X + 1) := by
  obtain ⟨h₁, h₂, h₁₁, h₂₂⟩ := block_charpolys
  calc
    coupled.charpoly = leftBlock.charpoly * scalarOne.charpoly + jordan.charpoly *
        rightBlock.charpoly - jordan.charpoly * scalarOne.charpoly :=
      Matrix.charpoly_fromBlocks_add_vecMulVec jordan scalarOne x y
    _ = _ := by rw [h₁, h₂, h₁₁, h₂₂]; ring

example : rootMultiplicity 1 coupled.charpoly = 1 := by
  have h : ¬(X ^ 2 - 3 * X + 1 : ℚ[X]).IsRoot 1 := by norm_num [IsRoot]
  have hn := coupled.charpoly_monic.ne_zero
  rw [coupled_charpoly] at hn ⊢
  rw [rootMultiplicity_mul hn, rootMultiplicity_eq_zero h, add_zero]
  simpa using (rootMultiplicity_X_sub_C_self (x := (1 : ℚ)))

example : coupled.charpoly ≠ leftBlock.charpoly * rightBlock.charpoly := by
  intro he
  have h := congrArg (eval (1 : ℚ)) he
  norm_num [coupled_charpoly, block_charpolys.2.2.1, block_charpolys.2.2.2] at h

private noncomputable abbrev spec {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ) :=
  spectrum ℂ (M.map (algebraMap ℚ ℂ))

private lemma mem_spec {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ) (z : ℂ) :
    z ∈ spec M ↔ aeval z M.charpoly = 0 := by
  rw [spec, mem_spectrum_iff_isRoot_charpoly, charpoly_map, IsRoot.def, eval_map_algebraMap]

example : spec coupled ∩ spec jordan = {1} ∧ spec coupled ∩ spec scalarOne = {1} := by
  obtain ⟨h₁, h₂, h₁₁, h₂₂⟩ := block_charpolys
  have hd : Disjoint (spec jordan) (spec leftBlock) ∧
      Disjoint (spec scalarOne) (spec rightBlock) := by
    simp only [Set.disjoint_left, mem_spec, h₁, h₂, h₁₁, h₂₂, map_pow, map_sub, map_one,
      map_mul, map_ofNat, aeval_X, sq_eq_zero_iff, sub_eq_zero]
    constructor <;> rintro z rfl <;> norm_num
  have h := Matrix.spectrum_inter_fromBlocks_add_vecMulVec (L := ℂ) jordan scalarOne x y hd.1 hd.2
  have hc : spec jordan ∩ spec scalarOne = {1} := by
    ext z
    simp [mem_spec, h₁, h₂, sub_eq_zero]
  exact ⟨h.1.symm.trans hc, h.2.symm.trans hc⟩

private def singletons (u v : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, 0; 0, 2] + vecMulVec ![u, v] ![1, 1]

private lemma singletons_charpoly (u v : ℚ) :
    (singletons u v).charpoly = X ^ 2 - (C u + C v + 2) * X + 2 * C u := by
  rw [charpoly, det_fin_two]
  norm_num [singletons, charmatrix_apply, diagonal_apply, vecMulVec_apply, vecHead, vecTail,
    C_ofNat]
  ring

example : (singletons 1 1).charpoly = X ^ 2 - 4 * X + 2 ∧
    ¬(singletons 1 1).charpoly.IsRoot 0 ∧ ¬(singletons 1 1).charpoly.IsRoot 2 := by
  norm_num [singletons_charpoly, IsRoot]

-- Each unilateral root survives precisely when its own block is unchanged.
example (u v : ℚ) : ((singletons u v).charpoly.IsRoot 0 ↔ u = 0) ∧
    ((singletons u v).charpoly.IsRoot 2 ↔ v = 0) := by
  simp only [singletons_charpoly, IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
    eval_ofNat, eval_C]
  constructor <;> constructor <;> intro h <;> linarith

end BlockRankExamples
