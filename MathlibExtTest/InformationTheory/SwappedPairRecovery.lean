/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SwappedPairRecovery
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open InformationTheory Finset

example :
    let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let q : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
    let K : Fin 3 → Bool → ℝ := fun i b => if b = decide (i = 2) then 1 else 0
    let A := fun y => ∑ i, p i * K i y
    let B := fun y => ∑ i, q i * K i y
    let e := (∑ z : Fin 3 × Fin 3, min (p z.1 * q z.2) (q z.1 * p z.2)) / 2
    let f := (∑ z : Bool × Bool, min (A z.1 * B z.2) (B z.1 * A z.2)) / 2
    (∑ i, |p i - q i|) = (∑ y, |A y - B y|) ∧ e = 11 / 32 ∧ f = 3 / 8 ∧
      ¬ ∃ R : Bool → Fin 3 → ℝ, (∀ y i, 0 ≤ R y i) ∧ (∀ y, ∑ i, R y i = 1) ∧
        (fun i => ∑ y, A y * R y i) = p ∧ (fun i => ∑ y, B y * R y i) = q := by
  classical
  intro p q K A B e f
  have hp (i : Fin 3) : 0 ≤ p i := by fin_cases i <;> norm_num [p]
  have hq (i : Fin 3) : 0 ≤ q i := by fin_cases i <;> norm_num [q]
  have hK (i : Fin 3) (y : Bool) : 0 ≤ K i y := by
    dsimp only [K]
    split <;> norm_num
  have Kn (i : Fin 3) : ∑ y, K i y = 1 := by
    fin_cases i <;> norm_num [K, Fintype.sum_bool]
  have he : e = 11 / 32 := by
    norm_num [e, p, q, Fintype.sum_prod_type, Fin.sum_univ_succ, min_def]
  have hf : f = 3 / 8 := by
    norm_num [f, A, B, p, q, K, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Fintype.sum_bool, min_def]
  refine ⟨?_, he, hf, ?_⟩
  · norm_num [p, q, K, A, B, Fin.sum_univ_succ, Fintype.sum_bool]
  · intro reverse
    have h : e = f := (swapped_pair_recovery p q K hp hq
      (by norm_num [p, Fin.sum_univ_succ]) (by norm_num [q, Fin.sum_univ_succ]) hK Kn).2.mpr
        reverse
    rw [he, hf] at h
    norm_num at h
