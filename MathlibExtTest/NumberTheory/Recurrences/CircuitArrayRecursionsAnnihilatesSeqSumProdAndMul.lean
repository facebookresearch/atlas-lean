/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.CircuitArrayRecursionsAnnihilatesSeqSumProdAndMul

namespace MathlibExtTest.NumberTheory.Recurrences.CircuitArrayRecursionsAnnihilatesSeqSumProdAndMul

open MetaMathlibExt
open Polynomial

/-- Test-only: `X - C c` annihilates geometric sequences. -/
private theorem ann_pow (c : ℂ) : AnnihilatesSeq (X - C c) (fun s => c ^ s) := by
  intro s
  have e : (X - C c : ℂ[X]) = X + C (-c) := by
    rw [sub_eq_add_neg, ← C_neg]
  rw [e, Polynomial.sum_add_index _ _ _ (fun i => zero_mul _)
    (fun a b₁ b₂ => add_mul _ _ _)]
  have hX : (fun i a => a * (fun s => c ^ s) (s + i)) 1 0 = 0 := zero_mul _
  have hC : (fun i a => a * (fun s => c ^ s) (s + i)) 0 0 = 0 := zero_mul _
  rw [Polynomial.sum_X_index hX, Polynomial.sum_C_index hC]
  simp only [add_zero, one_mul, pow_succ]
  ring

/-- Test-only: part (i) for two geometric sequences. -/
private theorem ann_two (a b c₁ c₂ : ℂ) : AnnihilatesSeq ((X - C a) * (X - C b))
    (fun s => c₁ * a ^ s + c₂ * b ^ s) := by
  set A : ℕ → ℂ[X] := fun i => if i = 0 then (X - C a) else (X - C b) with hA
  set G : ℕ → ℕ → ℂ := fun i s => if i = 0 then a ^ s else b ^ s with hG
  set c : ℕ → ℂ := fun i => if i = 0 then c₁ else c₂ with hc
  have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by decide
  have hA0 : A 0 = X - C a := by simp [hA]
  have hA1 : A 1 = X - C b := by simp [hA]
  have hG0 : G 0 = fun s => a ^ s := by
    funext s
    simp [hG]
  have hG1 : G 1 = fun s => b ^ s := by
    funext s
    simp [hG]
  have hc0 : c 0 = c₁ := by simp [hc]
  have hc1 : c 1 = c₂ := by simp [hc]
  have hmem : ∀ i ∈ ({0, 1} : Finset ℕ), AnnihilatesSeq (A i) (G i) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [hA0, hG0]; exact ann_pow a
    · rw [hA1, hG1]; exact ann_pow b
  have h := (annihilatesSeq_sum_prod_and_mul).1 ({0, 1} : Finset ℕ) A G c hmem
  have hP : (∏ i ∈ ({0, 1} : Finset ℕ), A i) = (X - C a) * (X - C b) := by
    simp only [Finset.prod_insert h01, Finset.prod_singleton, hA0, hA1]
  have hS : (fun s => ∑ i ∈ ({0, 1} : Finset ℕ), c i * G i s)
      = fun s => c₁ * a ^ s + c₂ * b ^ s := by
    funext s
    simp only [Finset.sum_insert h01, Finset.sum_singleton, hc0, hc1, hG0, hG1]
  rw [hP, hS] at h
  exact h

-- Part (i) on `s ↦ 5 * 2 ^ s + 7 * 3 ^ s`.
example : AnnihilatesSeq ((X - C 2) * (X - C 3) : ℂ[X])
    (fun s => 5 * (2 : ℂ) ^ s + 7 * (3 : ℂ) ^ s) :=
  ann_two 2 3 5 7

-- Part (ii): `(X - 6) * (X - 10)` annihilates `s ↦ 2 ^ s * (3 ^ s + 5 ^ s)`.
example : AnnihilatesSeq ((X - C 6) * (X - C 10) : ℂ[X])
    (fun s => (2 : ℂ) ^ s * ((3 : ℂ) ^ s + (5 : ℂ) ^ s)) := by
  have hp1 : (X - C (2 : ℂ) : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 2
  have hp2 : ((X - C (3 : ℂ)) * (X - C (5 : ℂ)) : ℂ[X]) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero 3) (Polynomial.X_sub_C_ne_zero 5)
  have hG1 : AnnihilatesSeq (X - C (2 : ℂ)) (fun s => (2 : ℂ) ^ s) := ann_pow 2
  have hG2 : AnnihilatesSeq ((X - C (3 : ℂ)) * (X - C (5 : ℂ)))
      (fun s => (3 : ℂ) ^ s + (5 : ℂ) ^ s) := by
    have h := ann_two 3 5 1 1
    simpa [one_mul] using h
  have h := (annihilatesSeq_sum_prod_and_mul.{0, 0}).2 _ _ _ _ hp1 hp2 hG1 hG2
  have hr1 : (X - C (2 : ℂ) : ℂ[X]).roots = {2} := Polynomial.roots_X_sub_C 2
  have hr2 : (((X - C (3 : ℂ)) * (X - C (5 : ℂ))) : ℂ[X]).roots = {3} + {5} := by
    rw [Polynomial.roots_mul hp2, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rw [hr1, hr2] at h
  have e1 : ((2, 3) : ℂ × ℂ).1 * (2, 3).2 = 6 := by norm_num
  have e2 : ((2, 5) : ℂ × ℂ).1 * (2, 5).2 = 10 := by norm_num
  have hQ : (((({2} : Multiset ℂ) ×ˢ ({3} + {5})).map
      (fun r => X - C (r.1 * r.2)))).prod = (X - C 6) * (X - C 10) := by
    simp only [Multiset.product_add, Multiset.product_singleton, Multiset.map_add,
      Multiset.map_singleton, Multiset.prod_add, Multiset.prod_singleton]
    rw [e1, e2]
  rw [hQ] at h
  exact h

end MathlibExtTest.NumberTheory.Recurrences.CircuitArrayRecursionsAnnihilatesSeqSumProdAndMul
