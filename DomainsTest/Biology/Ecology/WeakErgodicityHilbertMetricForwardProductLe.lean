/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.WeakErgodicityHilbertMetricForwardProductLe

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for uniform geometric contraction

Two-dimensional ergodic sets with block lengths one and two satisfy the contraction
bound for distinct initial vectors with zero coordinates, including boundary and leftover times.

Sources: A. López, *Problems in Stable Population Theory*, Office of Population Research,
Princeton (1961), chs. III–IV; J. E. Cohen, "Ergodicity of age structure in populations with
Markovian vital rates, II", Adv. Appl. Probab. 9 (1977) 18–37, p. 19; J. E. Cohen,
"Multiregional age-structured populations with changing rates: weak and stochastic ergodic
theorems" (1982), §3, pp. 481–484, citing J. Hajnal (1976) for ergodic sets and
Golubitsky, Keeler and Rothschild (1975) for the uniform contraction.
-/

@[expose] public section

namespace DomainsTest.Biology.Ecology.WeakErgodicityHilbertMetricForwardProductLe

open Matrix WantedExt.Biology.Ecology.WeakErgodicityWanted

private def positiveMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

private lemma positiveMatrix_ergodic : IsErgodicSet {positiveMatrix} 1 (1 / 2) := by
  refine ⟨by decide, by norm_num, ?_, ?_, ?_⟩
  · intro M hM i j
    have h : M = positiveMatrix := Set.mem_singleton_iff.mp hM
    subst M
    fin_cases i <;> fin_cases j <;> norm_num [positiveMatrix]
  · intro Ms hMs i j
    have h : Ms = fun _ => positiveMatrix := funext fun k => Set.mem_singleton_iff.mp (hMs k)
    rw [h]
    fin_cases i <;> fin_cases j <;> norm_num [List.ofFn_succ, positiveMatrix]
  · intro M hM i j k l hij
    have h : M = positiveMatrix := Set.mem_singleton_iff.mp hM
    subst M
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [positiveMatrix] at hij ⊢

private def primitiveMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]

private lemma primitiveMatrix_ergodic : IsErgodicSet {primitiveMatrix} 2 1 := by
  refine ⟨by decide, by norm_num, ?_, ?_, ?_⟩
  · intro M hM i j
    have h : M = primitiveMatrix := Set.mem_singleton_iff.mp hM
    subst M
    fin_cases i <;> fin_cases j <;> norm_num [primitiveMatrix]
  · intro Ms hMs i j
    have h : Ms = fun _ => primitiveMatrix := funext fun k => Set.mem_singleton_iff.mp (hMs k)
    rw [h]
    fin_cases i <;> fin_cases j <;>
      norm_num [List.ofFn_succ, primitiveMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · intro M hM i j k l hij
    have h : M = primitiveMatrix := Set.mem_singleton_iff.mp hM
    subst M
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [primitiveMatrix] at *

example : ¬ (∀ i j, 0 < primitiveMatrix i j) := by
  intro h
  have := h 1 1
  norm_num [primitiveMatrix] at this

example : ∃ D K : ℝ, 0 < D ∧ 0 < K ∧ K < 1 ∧
    ∀ t, 1 ≤ t →
      (∀ i, 0 < (forwardProduct (fun _ => positiveMatrix) t *ᵥ ![1, 0]) i) ∧
      (∀ i, 0 < (forwardProduct (fun _ => positiveMatrix) t *ᵥ ![0, 1]) i) ∧
      hilbertMetric (forwardProduct (fun _ => positiveMatrix) t *ᵥ ![1, 0])
        (forwardProduct (fun _ => positiveMatrix) t *ᵥ ![0, 1]) ≤ D * K ^ t := by
  obtain ⟨D, K, hD, hK, hK1, h⟩ :=
    hilbertMetric_forwardProduct_le (by decide) positiveMatrix_ergodic
  refine ⟨D, K, hD, hK, hK1, h (fun _ => positiveMatrix) (fun _ => Set.mem_singleton _)
    ![1, 0] ![0, 1] ?_ ?_ ?_ ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro h0; have := congrFun h0 0; norm_num at this
  · intro i; fin_cases i <;> norm_num
  · intro h0; have := congrFun h0 1; norm_num at this

example : ∃ D K : ℝ, 0 < D ∧ 0 < K ∧ K < 1 ∧
    ∀ t, 2 ≤ t →
      (∀ i, 0 < (forwardProduct (fun _ => primitiveMatrix) t *ᵥ ![1, 0]) i) ∧
      (∀ i, 0 < (forwardProduct (fun _ => primitiveMatrix) t *ᵥ ![0, 1]) i) ∧
      hilbertMetric (forwardProduct (fun _ => primitiveMatrix) t *ᵥ ![1, 0])
        (forwardProduct (fun _ => primitiveMatrix) t *ᵥ ![0, 1]) ≤ D * K ^ t := by
  obtain ⟨D, K, hD, hK, hK1, h⟩ :=
    hilbertMetric_forwardProduct_le (by decide) primitiveMatrix_ergodic
  refine ⟨D, K, hD, hK, hK1, h (fun _ => primitiveMatrix) (fun _ => Set.mem_singleton _)
    ![1, 0] ![0, 1] ?_ ?_ ?_ ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro h0; have := congrFun h0 0; norm_num at this
  · intro i; fin_cases i <;> norm_num
  · intro h0; have := congrFun h0 1; norm_num at this

private def secondPositiveMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]

private lemma twoMatrix_ergodic :
    IsErgodicSet {positiveMatrix, secondPositiveMatrix} 1 (1 / 2) := by
  refine ⟨by decide, by norm_num, ?_, ?_, ?_⟩
  · intro M hM i j
    rcases Set.mem_insert_iff.mp hM with rfl | hM
    · fin_cases i <;> fin_cases j <;> norm_num [positiveMatrix]
    · have h : M = secondPositiveMatrix := Set.mem_singleton_iff.mp hM
      subst M
      fin_cases i <;> fin_cases j <;> norm_num [secondPositiveMatrix]
  · intro Ms hMs i j
    have h : Ms 0 = positiveMatrix ∨ Ms 0 = secondPositiveMatrix := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hMs 0
    rcases h with h | h
    · fin_cases i <;> fin_cases j <;> norm_num [List.ofFn_succ, h, positiveMatrix]
    · fin_cases i <;> fin_cases j <;> norm_num [List.ofFn_succ, h, secondPositiveMatrix]
  · intro M hM i j k l hij
    rcases Set.mem_insert_iff.mp hM with rfl | hM
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        norm_num [positiveMatrix] at hij ⊢
    · have h : M = secondPositiveMatrix := Set.mem_singleton_iff.mp hM
      subst M
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        norm_num [secondPositiveMatrix] at hij ⊢

private def alternatingSequence (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if Even t then positiveMatrix else secondPositiveMatrix

example : alternatingSequence 0 ≠ alternatingSequence 1 := by
  intro h
  have := congrArg (fun M => M 0 0) h
  norm_num [alternatingSequence, positiveMatrix, secondPositiveMatrix] at this

example : ∃ D K : ℝ, 0 < D ∧ 0 < K ∧ K < 1 ∧
    ∀ t, 1 ≤ t →
      (∀ i, 0 < (forwardProduct alternatingSequence t *ᵥ ![1, 0]) i) ∧
      (∀ i, 0 < (forwardProduct alternatingSequence t *ᵥ ![0, 1]) i) ∧
      hilbertMetric (forwardProduct alternatingSequence t *ᵥ ![1, 0])
        (forwardProduct alternatingSequence t *ᵥ ![0, 1]) ≤ D * K ^ t := by
  obtain ⟨D, K, hD, hK, hK1, h⟩ :=
    hilbertMetric_forwardProduct_le (by decide) twoMatrix_ergodic
  have hA : ∀ t, alternatingSequence t ∈ ({positiveMatrix, secondPositiveMatrix} :
      Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
    intro t
    unfold alternatingSequence
    split_ifs <;> simp
  refine ⟨D, K, hD, hK, hK1, h alternatingSequence hA ![1, 0] ![0, 1] ?_ ?_ ?_ ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro h0; have := congrFun h0 0; norm_num at this
  · intro i; fin_cases i <;> norm_num
  · intro h0; have := congrFun h0 1; norm_num at this

end DomainsTest.Biology.Ecology.WeakErgodicityHilbertMetricForwardProductLe
