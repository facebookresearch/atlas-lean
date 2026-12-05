/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ArndtRestrictedPairs
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Tests for bounded Arndt compositions and the Padovan sequence -/

open MetaMathlibExt PowerSeries

-- At weight three the only choices are the singleton (3) and the pair (2,1).
-- Compute the two sides separately, using the bivariate pair formula and the Padovan recurrence.
example : (∑ k ∈ Finset.range 4, arndtCompositionCount (fun i => i ≤ 3) 3 k) = 2 ∧
    shiftedPadovanSequence 5 = 2 := by
  refine ⟨?_, ?_⟩
  · let S := fun i : ℕ => 0 < i ∧ i ≤ 3
    let Q (n : ℕ) := (((Finset.range n) ×ˢ (Finset.range n)).filter fun ij =>
      ij.2 < ij.1 ∧ S ij.1 ∧ S ij.2 ∧ ij.1 + ij.2 = n).card
    have h0 : Q 0 = 0 := by decide
    have h1 : Q 1 = 0 := by decide
    have h2 : Q 2 = 0 := by decide
    have h3 : Q 3 = 1 := by decide
    have h := arndtGF_mul_one_sub_pairs S (by decide)
    change arndtGF S * (1 - C (Polynomial.X ^ 2) * mk fun n => (Q n : Polynomial ℤ)) = _ at h
    rw [mul_sub, mul_one, mul_left_comm, sub_eq_iff_eq_add] at h
    have hbase := congrArg (coeff 0) h
    simp [h0, S] at hbase
    have ha : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
    have hweight := congrArg (coeff 3) h
    simp only [map_add, coeff_C_mul, coeff_one, coeff_mk] at hweight
    simp [coeff_mul, ha, h0, h1, h2, h3, S, hbase] at hweight
    have he := congrArg (Polynomial.evalRingHom (1 : ℤ)) hweight
    simp [coeff_arndtGF, arndtCompositionCount_pos_and] at he
    exact_mod_cast he
  · rw [show 5 = 2 + 3 by decide, shiftedPadovanSequence_add_three]
    rw [shiftedPadovanSequence_add_three 0]
    simp

example : (∑ k ∈ Finset.range 7, arndtCompositionCount (fun i => i ≤ 3) 6 k) =
    shiftedPadovanSequence 8 := sum_arndtCompositionCount_le_three 6
