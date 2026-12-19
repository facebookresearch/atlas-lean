/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SubfieldTraceRepair
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-! # Three binary helper answers for a quaternary affine word

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140; the following trace repair transcript and bandwidth comparison test the local refinements, not a repair example taken from the source.
-/

open Polynomial InformationTheory.TraceRepair Module Finset
private abbrev K := ZMod 2
private abbrev E := GaloisField 2 2
private noncomputable local instance : Fintype E := Fintype.ofFinite E
private lemma rank_two : finrank K E = 2 := GaloisField.finrank 2 (by decide)
private lemma four : Fintype.card E = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; decide
example (a u : E) : checkPoly K a u = C u + C (u ^ 2) * (X - C a) := by
  simp [checkPoly, rank_two, ZMod.card, sum_range_succ]

-- In characteristic two the trace of the unit in this quadratic extension is zero.
-- Its trace-zero elements are exactly zero and one.
private lemma tr_zero {v : E} (h : Algebra.trace K E v = 0) : v = 0 ∨ v = 1 := by
  have H := FiniteField.algebraMap_trace_eq_sum_pow K E v
  simp [h, rank_two, Nat.card_eq_fintype_card, ZMod.card, sum_range_succ] at H
  have prod : v * (v + 1) = 0 := by linear_combination -H
  rcases mul_eq_zero.mp prod with hz | hz
  · exact Or.inl hz
  · right; exact (add_eq_zero_iff_eq_neg.mp hz).trans (CharTwo.neg_eq _)

-- Lose the value at zero of f=X+1. Site 1 sends zero, the other two sites each send one.
-- The collected three bits recover 1, independent of the target basis.
open Classical in
example (b : Basis (Fin 2) K E) : repair K 0 b (fun x ↦ if x.val = 1 then 0 else 1) = 1 := by
  classical
  let f := (X + 1 : E[X]); have hf : f.degree < (2 : ℕ) := by
    change (X + C (1 : E)).degree < _; rw [degree_X_add_C]; decide
  have ok := exact_repair K 0 b f 2 hf (by norm_num [four, ZMod.card])
  have replies (x : {x : E // x ≠ 0}) :
      answer K 0 x (f.eval x.val) = if x.val = 1 then 0 else 1 := by
    by_cases hx : x.val = 1
    · simp [answer, f, hx, CharTwo.add_self_eq_zero]
    · rw [ite_eq_right hx]
      rcases (by decide : ∀ z : K, z = 0 ∨ z = 1) (answer K 0 x (f.eval x.val)) with h | h
      · exfalso; rcases tr_zero h with hv | hv <;> simp [f, div_eq_iff x.property] at hv
        exact hx ((add_eq_zero_iff_eq_neg.mp hv).trans (CharTwo.neg_eq _))
      · exact h
  simp_rw [replies] at ok; simpa [f] using ok

example : Nat.card {x : E // x ≠ 0} = 3 ∧ (Fintype.card E - 1) * finrank K E = 6 := by
  have h := (bandwidth K (0 : E)).1; norm_num [four, rank_two] at *; exact h
