/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.DirectedResistanceInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A directed triangle with a bidirected leaf

The arcs are `0 → 1 → 2 → 0` and `0 ↔ 3`. The graph is balanced, but the diagonal
of its Moore–Penrose inverse varies along the directed cycle. Exact matrix arithmetic
checks the inverse formula and distinguishes it from the formula without the skew term.
-/

open Matrix Digraph.BalancedResistance

namespace DirectedResistanceTest

private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

private def G : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ j = 2) ∨
    (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 0)

private instance : DecidableRel G.Adj := fun i j ↦ by unfold G; infer_instance

example : G.Adj 0 1 ∧ ¬ G.Adj 1 0 := by decide

private lemma adj_eq : G.adjMatrix ℝ =
    !![0, 1, 0, 1; 0, 0, 1, 0; 1, 0, 0, 0; 1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma hbal (i : Fin 4) : ∑ j, G.adjMatrix ℝ i j = ∑ j, G.adjMatrix ℝ j i := by
  rw [adj_eq]
  fin_cases i <;> norm_num [Fin.sum_univ_four]

-- Every vertex reaches `0` and is reachable from `0`.
private lemma hconn (i j : Fin 4) : Relation.ReflTransGen G.Adj i j := by
  have into (k : Fin 4) : Relation.ReflTransGen G.Adj k 0 := by
    fin_cases k
    · exact .refl
    · exact .tail (.single (b := 2) (by decide)) (by decide)
    · exact .single (by decide)
    · exact .single (by decide)
  have out (k : Fin 4) : Relation.ReflTransGen G.Adj 0 k := by
    fin_cases k
    · exact .refl
    · exact .single (by decide)
    · exact .tail (.single (b := 1) (by decide)) (by decide)
    · exact .single (by decide)
  exact (into i).trans (out j)

private noncomputable abbrev L := laplacian G
private noncomputable abbrev R := resistanceMatrix G
private noncomputable abbrev t := weights G
private noncomputable abbrev correction := (L - Lᵀ)ᵀ *ᵥ L.moorePenrose.diag
private noncomputable abbrev denominator := t ⬝ᵥ (R *ᵥ t)

-- Use the public theorem with the actual adjacency and directed paths above.
example : 0 < denominator ∧ R.det ≠ 0 ∧
    R⁻¹ = (-(1 / 2) : ℝ) • L + denominator⁻¹ • vecMulVec t (t + correction) :=
  Digraph.BalancedResistance.inverse_formula G (by norm_num : 2 ≤ 4) hbal hconn

private def lapTable : M4 := !![2, -1, 0, -1; 0, 1, -1, 0; -1, 0, 1, 0; -1, 0, 0, 1]

private lemma lap_eq : L = lapTable := by
  change diagonal (fun i ↦ ∑ j, G.adjMatrix ℝ i j) - G.adjMatrix ℝ = lapTable
  rw [adj_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [lapTable, diagonal_apply, Fin.sum_univ_four]

private noncomputable def penroseTable : M4 := (1 / 4 : ℝ) •
  !![1, 0, -1, 0; -1, 2, 1, -2; 0, -1, 2, -1; 0, -1, -2, 3]

-- Both Penrose products are the orthogonal projection onto the zero-sum vectors.
private noncomputable def projTable : M4 := (1 / 4 : ℝ) •
  !![3, -1, -1, -1; -1, 3, -1, -1; -1, -1, 3, -1; -1, -1, -1, 3]

private lemma moorePenrose_eq : L.moorePenrose = penroseTable := by
  rw [lap_eq]
  symm
  apply IsMoorePenroseInverse.eq_moorePenrose
  have h₁ : lapTable * penroseTable = projTable := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four, lapTable, penroseTable, projTable]
  have h₂ : penroseTable * lapTable = projTable := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four, lapTable, penroseTable, projTable]
  unfold IsMoorePenroseInverse
  rw [h₁, h₂]
  have hs : projTableᵀ = projTable := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨?_, ?_, hs, hs⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, projTable, lapTable, penroseTable]

private lemma resistance_eq : R = (1 / 4 : ℝ) •
    !![0, 3, 5, 4; 5, 0, 2, 9; 3, 6, 0, 7; 4, 7, 9, 0] := by
  ext i j
  change L.moorePenrose i i + L.moorePenrose j j - 2 * L.moorePenrose i j = _
  rw [moorePenrose_eq]
  fin_cases i <;> fin_cases j <;> norm_num [penroseTable]

private lemma tau_eq : t = ![-1 / 4, 1 / 2, 3 / 4, 1] := by
  funext i
  change 2 - ∑ j, G.adjMatrix ℝ i j * R j i = _
  rw [resistance_eq, adj_eq]
  fin_cases i <;> norm_num [Fin.sum_univ_four]

-- At vertex `1`, using forward resistance would give `3/2`, not `1/2`.
example : t 1 ≠ 2 - ∑ j, G.adjMatrix ℝ 1 j * R 1 j := by
  rw [tau_eq, adj_eq, resistance_eq]
  norm_num [Fin.sum_univ_four]

private lemma correction_eq : correction = ![0, 1 / 4, -1 / 4, 0] := by
  unfold correction
  rw [moorePenrose_eq, lap_eq]
  funext j
  change (∑ i, (lapTable i j - lapTable j i) * penroseTable i i) = _
  fin_cases j <;> norm_num [Fin.sum_univ_four, penroseTable, lapTable]

example : correction ≠ 0 := by
  rw [correction_eq]
  intro h
  have := congrFun h 1
  norm_num at this

private lemma denominator_eq : denominator = 37 / 8 := by
  unfold denominator
  rw [tau_eq, resistance_eq]
  norm_num [dotProduct, mulVec, Fin.sum_univ_four]

private noncomputable def inverseTable : M4 := (1 / 74 : ℝ) •
  !![-73, 34, -2, 33; -2, -31, 41, 8; 34, 9, -31, 12; 33, 12, 8, -21]

-- Compute the inverse independently of the public theorem.
private lemma inverse_eq : R⁻¹ = inverseTable := by
  apply inv_eq_right_inv
  rw [resistance_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, inverseTable, Matrix.one_apply]

-- Without the correction, entry `(0, 1)` would be `35/74` instead of `34/74`.
example : R⁻¹ ≠ (-(1 / 2) : ℝ) • L + denominator⁻¹ • vecMulVec t t := by
  rw [inverse_eq, denominator_eq, tau_eq, lap_eq]
  intro h
  have := congrArg (fun M : M4 ↦ M 0 1) h
  norm_num [inverseTable, lapTable, vecMulVec_apply] at this

end DirectedResistanceTest

open Digraph.BalancedResistance Matrix

-- For one vertex, even a self-loop cannot produce a positive denominator.
example (G : Digraph (Fin 1)) [DecidableRel G.Adj] :
    resistanceMatrix G = 0 ∧ weights G ⬝ᵥ (resistanceMatrix G *ᵥ weights G) = 0 := by
  have hL : laplacian G = 0 := by
    ext i j
    simpa only [Subsingleton.elim i 0, Subsingleton.elim j 0, laplacian, Matrix.sub_apply,
      Matrix.diagonal_apply_eq, Fin.sum_univ_one, Matrix.zero_apply] using
      sub_self (G.adjMatrix ℝ 0 0)
  have hR : resistanceMatrix G = 0 := by
    ext i j
    simp [resistanceMatrix, hL]
  exact ⟨hR, by rw [hR, zero_mulVec, dotProduct_zero]⟩
