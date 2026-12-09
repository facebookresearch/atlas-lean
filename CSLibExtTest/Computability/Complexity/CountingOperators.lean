/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.CountingOperators

/-! # Tests for counting operators on decision complexity classes -/

namespace Cslib.Complexity.ClassOperators

open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.ComplexityTheory (DecisionProblem)

private def pairTest : DecisionProblem := fun s =>
  match bitDecode (α := List Bool × List Bool) s with
  | some ([true], [a, b]) => !(a && b)
  | some ([false], [a, _]) => a
  | _ => false

-- The two positions are distinguished by the canonical encoding; the counts are of witnesses.
example : acceptCount pairTest [true] 2 = 3 ∧ acceptCount pairTest [false] 2 = 2 ∧
    acceptCount pairTest [true] 1 = 0 := by
  decide +kernel

-- A yes-instance with three out of four agreements passes the two-thirds threshold. A
-- no-instance with just one agreement does not; two accepting witnesses have even parity.
example : 2 * 2 ^ 2 ≤ 3 * agreementCount pairTest [true] 2 true ∧
    ¬(2 * 2 ^ 2 ≤ 3 * agreementCount pairTest [true] 2 false) ∧
    Odd (acceptCount pairTest [true] 2) ∧ ¬Odd (acceptCount pairTest [false] 2) := by
  decide +kernel

-- With zero random bits, the one empty coin string still counts as an agreeing answer.
example : (fun _ => false : DecisionProblem) ∈ BP {(fun _ => false : DecisionProblem)} := by
  refine ⟨0, (fun _ => false), by simp, fun x => ?_⟩
  simp [agreementCount, seedAnswer]

-- This problem accepts exactly the two length-two witnesses that start with `true`.
private def twoAccept : DecisionProblem := fun s =>
  match bitDecode (α := List Bool × List Bool) s with
  | some (_, w) => decide (w.length = 2 ∧ w.head? = some true)
  | none => false

-- There is a length with nonzero acceptance, but none with odd acceptance.
example : (fun _ => true : DecisionProblem) ∉ Parity {twoAccept} := by
  have counts : ∀ m, acceptCount twoAccept [] m = 0 ∨ acceptCount twoAccept [] m = 2 := by
    intro m
    unfold acceptCount agreementCount
    simp only [seedAnswer, twoAccept, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
      List.length_ofFn, decide_eq_true_eq]
    by_cases hm : m = 2
    · subst hm; right; decide
    · left; simp [hm]
  rintro ⟨p, A, hA, h⟩
  rw [Set.mem_singleton_iff] at hA
  subst hA
  have hx := (h []).1 rfl
  rcases counts (p.eval ([] : List Bool).length) with hz | ht
  · rw [hz] at hx; exact absurd hx (by decide)
  · rw [ht] at hx; exact absurd hx (by decide)

-- A single class member must serve both inputs of the same length.
example : (fun x => decide (x = [true]) : DecisionProblem) ∉
    Parity {(fun _ => true : DecisionProblem), (fun _ => false : DecisionProblem)} := by
  rintro ⟨p, A, hA, h⟩
  have ht := (h [true]).1 (by decide)
  have hf := h [false]
  rcases hA with rfl | rfl
  · simp [acceptCount, agreementCount, seedAnswer, Finset.card_univ] at ht hf
    exact (Nat.not_even_iff_odd.2 ht) hf
  · simp [acceptCount, agreementCount, seedAnswer] at ht

end Cslib.Complexity.ClassOperators
