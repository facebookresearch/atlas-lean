/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.TannerCheckDependencies
import Mathlib.Data.Fin.VecNotation

/-! # One redundant local check around a cycle

Source: V. Guruswami, A. Rudra, and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
August 26, 2025 version, §11.4, Lemma 11.4.3, p. 216, gives a binary design lower bound.
The ternary cycle, its dependency space and the repeated-port diagnostic are examples here. -/

namespace TannerCheckDependenciesTests

open Cslib.CodingTheory.TannerChecks Cslib.CodingTheory LinearCode LinearMap Module Matrix

private abbrev F := ZMod 3
private def rep (n : ℕ) : LinearCode F (Fin n) := (LinearMap.const (ι := Fin n) (R := F)).range
private def port (j : Fin 3) : Fin 2 → Fin 3 := ![j, j + 1]
private abbrev localCodes := fun _ : Fin 3 ↦ rep 2

private lemma dim_rep (n : ℕ) [NeZero n] : finrank F (rep n) = 1 := by
  have hin : Function.Injective (LinearMap.const (ι := Fin n) (R := F) (M₂ := F)) :=
    fun x y h ↦ congrFun h 0
  exact (finrank_range_of_inj hin).trans (finrank_self F)

-- The three ordered views require x₀=x₁, x₁=x₂, x₂=x₀. Only two of them are independent.
private lemma cycle_code : code port localCodes = rep 3 := by
  ext x; rw [Cslib.CodingTheory.TannerChecks.code, Submodule.mem_iInf]
  constructor
  · intro h
    have edge (j : Fin 3) : x j = x (j + 1) := by
      obtain ⟨a, ha⟩ := h j
      exact (congrFun ha (0 : Fin 2)).symm.trans (congrFun ha (1 : Fin 2))
    refine ⟨x 0, ?_⟩
    funext i; fin_cases i
    · rfl
    · exact edge 0
    · exact (edge 0).trans (edge 1)
  · rintro ⟨a, rfl⟩ j; exact ⟨a, rfl⟩

private lemma cycle_dims : finrank F (code port localCodes) = 1 ∧
    finrank F (assembly port localCodes).ker = 1 ∧
    finrank F (assembly port localCodes).range = 2 := by
  have h := (dimension_defect port localCodes).1
  have hr := (dual_eq_range port localCodes).2
  have hdim : finrank F (code port localCodes) = 1 := by rw [cycle_code, dim_rep]
  change finrank F (code port localCodes) + (∑ _ : Fin 3, (2 - finrank F (rep 2))) =
    3 + finrank F (assembly port localCodes).ker at h
  rw [hdim, dim_rep, Fin.sum_univ_three] at h
  rw [hdim, Fintype.card_fin] at hr
  exact ⟨hdim, by omega, by omega⟩

-- Witness the dependency using actual local dual words: (1,-1) on every oriented edge
-- cancels at every vertex, though each local coefficient vector is nonzero.
private def edgeCheck : Fin 2 → F := ![1, -1]
private lemma check_mem : edgeCheck ∈ (rep 2).dual := by
  apply mem_dual.mpr
  rintro _ ⟨a, rfl⟩; simp [edgeCheck, dotProduct, Fin.sum_univ_two, LinearMap.const_apply]
private def relation (_ : Fin 3) : (rep 2).dual := ⟨edgeCheck, check_mem⟩

example : assembly port localCodes relation = 0 ∧ relation ≠ 0 := by
  constructor
  · funext i; fin_cases i <;>
      simp [assembly, Fin.sum_univ_three, Fin.sum_univ_two, relation, edgeCheck, port]
  · intro h
    have he := congrArg (fun a : (j : Fin 3) → localCodes j |>.dual ↦ (a 0).val 0) h
    exact one_ne_zero he

-- If two ports of one local difference check read the same variable, the coefficients add
-- to zero (rather than overwriting the global column). The assembled matrix is zero.
example : checkMatrix (fun (_ : Unit) (_ : Fin 2) ↦ (0 : Fin 1))
    (fun (_ : Unit) (_ : Fin 1) ↦ edgeCheck) = 0 := by
  funext ⟨j, b⟩ i; fin_cases i; simp [checkMatrix, Fin.sum_univ_two, edgeCheck]

-- Present each of the three differences twice. There are now six raw rows but still only
-- two independent checks: the three within-edge repetitions add to the one cycle relation.
private def doubled : Matrix (Fin 2) (Fin 2) F := fun _ ↦ edgeCheck
private lemma same_local : ofParityCheck doubled = rep 2 := by
  ext x; rw [mem_ofParityCheck]
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [syndrome, mulVec, dotProduct, Fin.sum_univ_two, doubled, edgeCheck] at h0
    refine ⟨x 0, ?_⟩; funext i; fin_cases i
    · rfl
    · exact eq_neg_of_add_eq_zero_left h0 |>.trans (neg_neg _)
  · rintro ⟨a, rfl⟩; funext i
    simp [syndrome, mulVec, dotProduct, Fin.sum_univ_two, doubled, edgeCheck, LinearMap.const_apply]

example : finrank F (checkMatrix port (fun _ ↦ doubled)).vecMulLinear.ker = 4 := by
  have hr := finrank_ofParityCheck doubled
  rw [same_local, dim_rep, Fintype.card_fin] at hr
  have hl := doubled.vecMulLinear.finrank_range_add_finrank_ker
  change finrank F (ofGenerator doubled) + _ = _ at hl
  rw [finrank_ofGenerator, finrank_fin_fun] at hl
  have h := presentation_defect port (fun _ ↦ doubled)
  have e : (fun _ : Fin 3 ↦ ofParityCheck doubled) = localCodes := funext fun _ ↦ same_local
  have he := congrArg (fun C : Fin 3 → LinearCode F (Fin 2) ↦ finrank F (assembly port C).ker) e
  have hi : finrank F (assembly port (fun _ ↦ ofParityCheck doubled)).ker = 1 :=
    he.trans cycle_dims.2.1
  rw [hi, Fin.sum_univ_three] at h; omega

end TannerCheckDependenciesTests
