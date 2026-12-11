/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OptimalAssignmentSupport
import Mathlib.Tactic

/-! # Recombining optimal edges and detecting tight edges that cannot extend -/

open Matrix Set Finset
open MathlibExt.Combinatorics.SquareAssignment

namespace MathlibExtTest.OptimalAssignmentSupport

-- The identity and a simultaneous swap of two disjoint pairs are optimal. Swapping just
-- one pair mixes edges from the two witnesses and produces a different optimal assignment.
private def blocks : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i.val / 2 = j.val / 2 then 1 else -1

private def both : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private def first : Equiv.Perm (Fin 4) := Equiv.swap 0 1

example : IsMaxOn (permValue blocks) Set.univ first ∧ first ≠ 1 ∧ first ≠ both := by
  have upper (σ : Equiv.Perm (Fin 4)) : permValue blocks σ ≤ 4 := calc
    _ ≤ ∑ _i : Fin 4, (1 : ℝ) := sum_le_sum fun i _ => by simp [blocks]; split_ifs <;> norm_num
    _ = 4 := by simp
  have opt (σ : Equiv.Perm (Fin 4)) (h : ∀ i, i.val / 2 = (σ i).val / 2) :
      IsMaxOn (permValue blocks) Set.univ σ := by
    have one i : blocks i (σ i) = 1 := ite_eq_left (h i)
    have e : permValue blocks σ = 4 := by simp [permValue, one]
    exact fun π _ => (upper π).trans_eq e.symm
  have e : ∀ i, first i = both i ∨ first i = i := by decide
  refine ⟨(optimal_perm_iff_edges ..).2 (fun i => ?_), by decide, by decide⟩
  rcases e i with h | h
  · exact ⟨both, opt both (by decide), h.symm⟩
  · exact ⟨1, opt 1 (by decide), h.symm⟩

private def triangular : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

-- Row potentials (1,1) and column potentials (0,0) certify the identity. The edge (0,1)
-- is itself tight, but using it forces (1,0), the strict edge, in every perfect matching.
private theorem unused_tight : triangular 0 1 = 1 + 0 ∧ ¬ optimalEdge triangular 0 1 := by
  constructor
  · norm_num [triangular]
  · rw [optimalEdge_iff_tight_extension triangular (fun _ => 1) (fun _ => 0)
      (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [triangular])
      ⟨1, by intro i; fin_cases i <;> norm_num [triangular]⟩]
    rintro ⟨σ, h, allTight⟩
    have other : σ 1 = 0 := by
      have ne : σ 1 ≠ 1 := fun e => (by decide : (0 : Fin 2) ≠ 1) (σ.injective (h.trans e.symm))
      exact ((by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) _).resolve_right ne
    have impossible := allTight 1
    norm_num [other, triangular] at impossible

-- For this whole one-parameter family of feasible fractional assignments, any positive
-- mass on the unused tight edge suffices to rule out optimality.
example (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![t, 1-t; 1-t, t]
    IsMaxOn (assignmentValue triangular) (doublyStochastic ℝ (Fin 2) : Set _) X ↔ t = 1 := by
  intro X
  have ds : X ∈ doublyStochastic ℝ (Fin 2) := by
    apply mem_doublyStochastic_iff_sum.mpr
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [X] <;> linarith [ht.1, ht.2]
    · fin_cases i <;> simp [X, Fin.sum_univ_two]
    · fin_cases j <;> simp [X, Fin.sum_univ_two]
  rw [fractional_optimal_iff_support triangular ds]
  have diag (i : Fin 2) : optimalEdge triangular i i := by
    apply (optimalEdge_iff_tight_extension triangular (fun _ => 1) (fun _ => 0)
      (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [triangular])
      ⟨1, by intro j; fin_cases j <;> norm_num [triangular]⟩ i i).2
    exact ⟨1, rfl, by intro j; fin_cases j <;> norm_num [triangular]⟩
  constructor
  · intro support
    by_contra h
    exact unused_tight.2 (support 0 1 (show 0 < 1 - t by linarith [ht.2, lt_of_le_of_ne ht.2 h]))
  · intro h i j pos
    by_cases eq : i = j
    · exact eq ▸ diag i
    · fin_cases i <;> fin_cases j <;> first | exact (eq rfl).elim | norm_num [X, h] at pos

end MathlibExtTest.OptimalAssignmentSupport
