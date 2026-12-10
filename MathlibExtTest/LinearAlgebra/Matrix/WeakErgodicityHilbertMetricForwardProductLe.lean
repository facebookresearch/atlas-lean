/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.WeakErgodicityHilbertMetricForwardProductLe

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for uniform geometric contraction

Two-dimensional ergodic sets with block lengths one and two satisfy the contraction
bound for distinct initial vectors with zero coordinates, including boundary and leftover times.
Focused examples fix the multiplication order of `forwardProduct` and the values of
`hilbertMetric`.

Sources: A. López, *Problems in Stable Population Theory*, Office of Population Research,
Princeton (1961), chs. III–IV; J. E. Cohen, "Ergodicity of age structure in populations with
Markovian vital rates, II", Adv. Appl. Probab. 9 (1977) 18–37, p. 19; J. E. Cohen,
"Multiregional age-structured populations with changing rates: weak and stochastic ergodic
theorems", ch. 9 of K. C. Land and A. Rogers (eds.), *Multidimensional Mathematical
Demography*, Academic Press, New York (1982), pp. 477–503, §3, pp. 480–484; J. Hajnal, "On
products of non-negative matrices", Math. Proc. Cambridge Philos. Soc. 79 (1976) 521–530, for
ergodic sets; M. Golubitsky, E. B. Keeler and M. Rothschild, "Convergence of the age-structure:
applications of the projective metric", Theor. Popul. Biol. 7 (1975) 84–93, for the uniform
contraction.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.Matrix.WeakErgodicityHilbertMetricForwardProductLe

open _root_.Matrix WantedExt.Biology.Ecology.WeakErgodicityWanted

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

-- `forwardProduct` multiplies later matrices on the left.
example (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) : forwardProduct A 2 = A 1 * A 0 := by
  simp [forwardProduct]

-- `hilbertMetric` on a concrete pair of positive vectors.
example : hilbertMetric (![1, 2] : Fin 2 → ℝ) ![2, 1] = Real.log 4 := by
  have h1 : (⨆ i, (![1, 2] : Fin 2 → ℝ) i / (![2, 1] : Fin 2 → ℝ) i) = 2 := by
    apply le_antisymm
    · exact ciSup_le fun i => by fin_cases i <;> norm_num
    · exact le_ciSup_of_le (Set.finite_range _).bddAbove 1 (by norm_num)
  have h2 : (⨆ i, (![2, 1] : Fin 2 → ℝ) i / (![1, 2] : Fin 2 → ℝ) i) = 2 := by
    apply le_antisymm
    · exact ciSup_le fun i => by fin_cases i <;> norm_num
    · exact le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by norm_num)
  rw [hilbertMetric, h1, h2, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

-- `hilbertMetric` vanishes on a positive vector and a positive multiple of it.
example {n : ℕ} (u : Fin n → ℝ) (hu : ∀ i, 0 < u i) {c : ℝ} (_hc : 0 < c) :
    hilbertMetric u (c • u) = 0 := by
  have h1 : ∀ i, u i / (c • u) i = c⁻¹ := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, mul_comm c (u i), ← div_div, div_self (hu i).ne', one_div]
  have h2 : ∀ i, (c • u) i / u i = c := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self (hu i).ne', mul_one]
  simp only [hilbertMetric, h1, h2]
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · simp
  · rw [ciSup_const, ciSup_const, Real.log_inv, neg_add_cancel]

end MathlibExtTest.LinearAlgebra.Matrix.WeakErgodicityHilbertMetricForwardProductLe
