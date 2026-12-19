/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.StronglyRegularEquiangularFrame
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Basic

/-! # Pentagon tests for the graph-to-frame construction -/

open Matrix SimpleGraph SimpleGraph.StronglyRegularFrame

namespace SimpleGraph.StronglyRegularFrame.Examples

private abbrev pentagon := cycleGraph 5
private abbrev Index := Unit ⊕ Fin 5

private lemma pentagon_isSRG : pentagon.IsSRGWith 5 2 0 1 where
  card := by decide
  regular _ := cycleGraph_degree_three_le
  of_adj := by decide
  of_not_adj := by unfold Pairwise; decide

local notation "B" => borderedSeidel (pentagon.adjMatrix ℝ)
local notation "b" => positiveAngle 5 2
local notation "G₅" => (1 + b • B)

private lemma pentagon_angle : b = 1 / Real.sqrt 5 := by
  have h : Real.sqrt 20 = 2 * Real.sqrt 5 := by
    rw [show (20 : ℝ) = 4 * 5 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  norm_num [positiveAngle, h]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma pentagon_bound : 1 + 5 * b ^ 2 = 2 := by
  rw [pentagon_angle, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

example : 2 * (2 : ℝ) + 1 - 5 = 0 := by norm_num

-- Rows and columns are in cyclic order. This table does not use graph adjacency.
private def pentagonSigns : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 1, -1, -1, 1;
     1, 0, 1, -1, -1;
     -1, 1, 0, 1, -1;
     -1, -1, 1, 0, 1;
     1, -1, -1, 1, 0]

private def borderedSigns : Matrix Index Index ℤ :=
  fromBlocks 0 (fun _ _ ↦ 1) (fun _ _ ↦ 1) pentagonSigns

private lemma old_entry (i j : Fin 5) : B (.inr i) (.inr j) =
    2 * pentagon.adjMatrix ℝ i j + (1 : Matrix (Fin 5) (Fin 5) ℝ) i j - 1 := rfl

private lemma pentagon_seidel : B = borderedSigns.map (Int.castRingHom ℝ) := by
  have ht : ∀ i j, pentagonSigns i j =
      (if i = j then 0 else if pentagon.Adj i j then 1 else -1) := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  ext (u | i) (w | j)
  · simp [borderedSeidel, borderedSigns, Matrix.fromBlocks]
  · simp [borderedSeidel, borderedSigns, Matrix.fromBlocks]
  · simp [borderedSeidel, borderedSigns, Matrix.fromBlocks]
  · rw [old_entry]
    change _ = ((pentagonSigns i j : ℤ) : ℝ)
    by_cases he : i = j
    · subst j
      simp [ht]
    · by_cases ha : pentagon.Adj i j <;> norm_num [ht, Matrix.one_apply, he, ha]

-- Check every entry of the integer square, without appealing to the frame theorem.
private lemma pentagon_seidel_sq : B ^ 2 = 5 := by
  have ht : ∀ i j, (borderedSigns ^ 2) i j = (5 : Matrix Index Index ℤ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  rw [pentagon_seidel, ← Matrix.map_pow, Matrix.ext ht]
  exact map_ofNat (Int.castRingHom ℝ).mapMatrix 5

-- Removing the apex removes one positive summand from each of the old row products.
local notation "H₅" => Matrix.submatrix B Sum.inr Sum.inr

private lemma unbordered_sq_offDiag {i j : Fin 5} (hne : i ≠ j) : (H₅ ^ 2) i j = -1 := by
  have ht : ∀ i j, i ≠ j → (pentagonSigns ^ 2) i j = -1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hH : H₅ = pentagonSigns.map (Int.castRingHom ℝ) := by rw [pentagon_seidel]; rfl
  rw [hH, ← Matrix.map_pow, Matrix.map_apply, ht _ _ hne]
  norm_num

private lemma unbordered_sq_ne_five : H₅ ^ 2 ≠ 5 := by
  intro h
  have hx := unbordered_sq_offDiag (i := 0) (j := 1) (by decide)
  norm_num [h, Matrix.ofNat_apply] at hx

private lemma gram_graph_entry (i j : Fin 5) (hne : i ≠ j) :
    G₅ (.inr i) (.inr j) = if pentagon.Adj i j then b else -b := by
  by_cases ha : pentagon.Adj i j <;> norm_num [old_entry, hne, ha]

example (i j : Fin 5) (ha : pentagon.Adj i j) : G₅ (.inr i) (.inr j) = b := by
  simp [gram_graph_entry i j ha.ne, ha]

example (i j : Fin 5) (ha : pentagonᶜ.Adj i j) : G₅ (.inr i) (.inr j) = -b := by
  simp [gram_graph_entry i j ha.ne, (compl_adj _ _ _).mp ha |>.2]

example (i : Fin 5) : G₅ (.inl ()) (.inr i) = b ∧ G₅ (.inr i) (.inl ()) = b := by
  simp [borderedSeidel, Matrix.fromBlocks]

example (i : Index) : B i i = 0 ∧ G₅ i i = 1 := by
  cases i with
  | inl u => simp [borderedSeidel, Matrix.fromBlocks]
  | inr j => simp [old_entry]

-- Column zero is the apex; column i + 1 corresponds to vertex i of the cycle.
private def pentagonIndex : Index ≃ Fin 6 :=
  (finOneEquiv.symm.sumCongr (Equiv.refl (Fin 5))).trans finSumFinEquiv

example : pentagonIndex (.inl ()) = 0 := rfl

example (i : Fin 5) : pentagonIndex (.inr i) = i.succ := by
  ext
  change 1 + i.val = i.val + 1
  omega

private lemma pentagon_synthesis : ∃ Φ : Matrix (Fin 3) (Fin 6) ℝ,
    Φᵀ * Φ = reindex pentagonIndex pentagonIndex (1 + (1 / Real.sqrt 5) • B) ∧
    Φ * Φᵀ = (2 : ℝ) • 1 := by
  obtain ⟨m, V, hg, ht, _, _, _, _, htrace, _⟩ :=
    exists_equiangular_tight_frame pentagon pentagon_isSRG (by decide) (by decide) (by decide)
  change (m : ℝ) * (1 + 5 * b ^ 2) = 5 + 1 at htrace
  rw [pentagon_bound] at htrace
  have hm : m = 3 := by exact_mod_cast (show (m : ℝ) = 3 by linarith)
  subst m
  refine ⟨V.submatrix id pentagonIndex.symm, ?_, ?_⟩
  · change Vᵀ.submatrix pentagonIndex.symm (Equiv.refl _) *
        V.submatrix (Equiv.refl _) pentagonIndex.symm = _
    rw [submatrix_mul_equiv, hg, ← pentagon_angle]
    rfl
  · change V.submatrix id pentagonIndex.symm * Vᵀ.submatrix pentagonIndex.symm id = _
    change V * Vᵀ = (1 + 5 * b ^ 2) • 1 at ht
    rw [submatrix_mul_equiv, submatrix_id_id, ht, pentagon_bound]

-- The triangular graph on two-element subsets of `Fin 6` and its complement are genuine
-- examples for which the coefficient `2k + 1 - v` is nonzero (respectively 2 and -2).
private abbrev pairGraph : SimpleGraph {p : Fin 6 × Fin 6 // p.1 < p.2} :=
  SimpleGraph.fromRel fun x y ↦ x.val.1 = y.val.1 ∨ x.val.2 = y.val.1 ∨ x.val.2 = y.val.2

private lemma pairGraph_isSRG : pairGraph.IsSRGWith 15 8 4 4 where
  card := by decide
  regular := by unfold SimpleGraph.IsRegularOfDegree; decide
  of_adj := by decide
  of_not_adj := by unfold Pairwise; decide

example : pairGraphᶜ.IsSRGWith 15 6 1 3 := pairGraph_isSRG.compl

example : positiveAngle 15 8 = 1 / 3 ∧ 16 / (1 + 15 * positiveAngle 15 8 ^ 2) = 6 := by
  norm_num [positiveAngle]

example : positiveAngle 15 6 = 1 / 5 ∧ 16 / (1 + 15 * positiveAngle 15 6 ^ 2) = 10 := by
  norm_num [positiveAngle]

-- Scalar check only: no 27-vertex graph is assumed or constructed.
example : positiveAngle 27 16 = 1 / 3 ∧ 28 / (1 + 27 * positiveAngle 27 16 ^ 2) = 7 := by
  norm_num [positiveAngle]

end SimpleGraph.StronglyRegularFrame.Examples
