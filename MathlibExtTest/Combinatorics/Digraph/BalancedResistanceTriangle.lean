/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.BalancedResistanceTriangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Orientation, equality, and the balance hypothesis for directed resistance

On a directed triangle the reverse direction costs twice as much as the forward direction.
Adding one reverse arc to a directed four-cycle gives a strongly connected but unbalanced
graph where the triangle inequality fails. The inverse matrices below are checked through
all four Moore–Penrose equations.
-/

open Finset Matrix Relation
namespace Digraph.BalancedResistance.Examples

private noncomputable def resistance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Digraph ι) [DecidableRel G.Adj] (i j : ι) : ℝ :=
  let A := G.adjMatrix ℝ
  let Q := (diagonal (fun a ↦ ∑ b, A a b) - A).moorePenrose
  Q i i + Q j j - 2 * Q i j

private def cyc3 : Digraph (Fin 3) := ⟨fun i j ↦ j = i + 1⟩
private instance : DecidableRel cyc3.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ = _))

private lemma connected3 (i j : Fin 3) : ReflTransGen cyc3.Adj i j := by
  have a := ReflTransGen.single (by decide : cyc3.Adj 0 1)
  have b := ReflTransGen.single (by decide : cyc3.Adj 1 2)
  have c := ReflTransGen.single (by decide : cyc3.Adj 2 0)
  fin_cases i <;> fin_cases j <;>
    first | exact .refl | exact a | exact b | exact c | exact a.trans b | exact b.trans c
          | exact c.trans a

private lemma balanced3 (i : Fin 3) : ∑ j, cyc3.adjMatrix ℕ i j = ∑ j, cyc3.adjMatrix ℕ j i := by
  revert i; decide

private def L₃ : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, 0; 0, 1, -1; -1, 0, 1]
private noncomputable def Q₃ : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • !![1, 0, -1; -1, 1, 0; 0, -1, 1]

private lemma lap3 : diagonal (fun i ↦ ∑ j, cyc3.adjMatrix ℝ i j) - cyc3.adjMatrix ℝ = L₃ := by
  let M : Matrix (Fin 3) (Fin 3) ℕ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  have h : cyc3.adjMatrix ℕ = M := by decide
  have e : cyc3.adjMatrix ℝ = M.map (Nat.castRingHom ℝ) := by
    ext i j
    rw [← Digraph.natCast_adjMatrix_apply, h]; rfl
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [M, L₃, Fin.sum_univ_three, Matrix.diagonal_apply]

private lemma mp3 : L₃.moorePenrose = Q₃ := by
  apply Eq.symm
  apply IsMoorePenroseInverse.eq_moorePenrose
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, L₃, Q₃]

private lemma values3 : resistance cyc3 0 1 = 2/3 ∧ resistance cyc3 1 2 = 2/3 ∧
    resistance cyc3 0 2 = 4/3 ∧ resistance cyc3 1 0 = 4/3 := by
  simp only [resistance, lap3, mp3]
  norm_num [Q₃]

example : resistance cyc3 0 2 = resistance cyc3 0 1 + resistance cyc3 1 2 ∧
    resistance cyc3 0 1 ≠ resistance cyc3 1 0 := by
  obtain ⟨h01, h12, h02, h10⟩ := values3
  norm_num [h01, h12, h02, h10]

example : (∀ i, resistance cyc3 i i = 0) ∧ (∀ i j, i ≠ j → 0 < resistance cyc3 i j) ∧
    ∀ i j k, resistance cyc3 i k ≤ resistance cyc3 i j + resistance cyc3 j k :=
  resistance_triangle cyc3 connected3 balanced3

-- A directed four-cycle with the extra edge 0 → 3. All original paths still exist.
private def extra : Digraph (Fin 4) := ⟨fun i j ↦ j = i + 1 ∨ (i = 0 ∧ j = 3)⟩
private instance : DecidableRel extra.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma connected4 (i j : Fin 4) : ReflTransGen extra.Adj i j := by
  have a := ReflTransGen.single (by decide : extra.Adj 0 1)
  have b := ReflTransGen.single (by decide : extra.Adj 1 2)
  have c := ReflTransGen.single (by decide : extra.Adj 2 3)
  have d := ReflTransGen.single (by decide : extra.Adj 3 0)
  fin_cases i <;> fin_cases j <;>
    first
    | exact .refl
    | assumption
    | exact a.trans b
    | exact b.trans c
    | exact c.trans d
    | exact d.trans a
    | exact (a.trans b).trans c
    | exact (b.trans c).trans d
    | exact (c.trans d).trans a
    | exact (d.trans a).trans b

example : (∑ j, extra.adjMatrix ℕ 0 j) = 2 ∧ (∑ j, extra.adjMatrix ℕ j 0) = 1 := by decide

private def Lrat : Matrix (Fin 4) (Fin 4) ℚ :=
  !![2, -1, 0, -1; 0, 1, -1, 0; 0, 0, 1, -1; -1, 0, 0, 1]
private def Qrat : Matrix (Fin 4) (Fin 4) ℚ :=
  (1 / 28 : ℚ) • !![9, 2, -5, -3; -7, 14, 7, -7; -3, -10, 11, 1; 1, -6, -13, 9]

private noncomputable abbrev L₄ := Lrat.map (Rat.castHom ℝ)
private noncomputable abbrev Q₄ := Qrat.map (Rat.castHom ℝ)

private lemma lap4 : diagonal (fun i ↦ ∑ j, extra.adjMatrix ℝ i j) - extra.adjMatrix ℝ = L₄ := by
  let M : Matrix (Fin 4) (Fin 4) ℕ := !![0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0]
  have h : extra.adjMatrix ℕ = M := by decide
  have e : extra.adjMatrix ℝ = M.map (Nat.castRingHom ℝ) := by
    ext i j
    rw [← Digraph.natCast_adjMatrix_apply, h]; rfl
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [M, L₄, Lrat, Fin.sum_univ_four, Matrix.diagonal_apply]

private lemma mp4 : L₄.moorePenrose = Q₄ := by
  apply Eq.symm
  apply IsMoorePenroseInverse.eq_moorePenrose
  have h : Lrat * Qrat * Lrat = Lrat ∧ Qrat * Lrat * Qrat = Qrat ∧
      (Lrat * Qrat)ᵀ = Lrat * Qrat ∧ (Qrat * Lrat)ᵀ = Qrat * Lrat := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide +kernel
  let f := fun (M : Matrix (Fin 4) (Fin 4) ℚ) ↦ M.map (Rat.castHom ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [f, Matrix.map_mul] using congrArg f h.1
  · simpa only [f, Matrix.map_mul] using congrArg f h.2.1
  · simpa only [f, Matrix.transpose_map, Matrix.map_mul] using congrArg f h.2.2.1
  · simpa only [f, Matrix.transpose_map, Matrix.map_mul] using congrArg f h.2.2.2

private lemma triangle_fails :
    ¬resistance extra 1 3 ≤ resistance extra 1 2 + resistance extra 2 3 := by
  simp only [resistance, lap4, mp4]
  norm_num [Q₄, Qrat]

example : resistance extra 1 3 - (resistance extra 1 2 + resistance extra 2 3) = 2/7 := by
  simp only [resistance, lap4, mp4]
  norm_num [Q₄, Qrat]

end Digraph.BalancedResistance.Examples
