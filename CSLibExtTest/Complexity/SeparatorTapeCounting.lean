/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.SeparatorTapeCounting
import Mathlib.Tactic

/-! # Overlapping equalities and a broken running-intersection assumption

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.2, Proposition 3.5, p. 53. The following finite constraint systems,
message counts and witnesses are examples supplied here.
-/

open SeparatorTapeCounting Finset

private def eqBit (x : Fin 2 → Bool) := x 0 == x 1
private def neBit (x : Fin 2 → Bool) := x 0 != x 1

-- On eight FULL tapes each equality fails four times: the union bound gives 1, not <1.
-- The two satisfying tapes are 000 and 111; the deterministic backpointers return 000.
example : let ps := [eqBit, eqBit]
    #{x : Fin 3 → Bool | x 0 ≠ x 1} + #{x : Fin 3 → Bool | x 1 ≠ x 2} = 8 ∧
    solve ps = (2, some (fun _ => false)) := by decide +kernel

-- The leading A=B and final A≠C conditions do not allow forgetting A and later treating it
-- as new. Unrolling the cycle to A,B,C,A' and omitting A'=A yields two *spurious* witnesses.
example : let ps := [eqBit, eqBit, neBit]
    (solve ps).1 = 2 ∧ (∀ x : Fin 4 → Bool, common ps x = true → x 0 ≠ x 3) ∧
    (¬∃ x : Fin 3 → Bool, x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 ≠ x 0) := by decide +kernel

-- Empty separator: opposing unit clauses at distinct positions do not constrain the same bit.
example : solve (w := 0) [fun x => x 0, fun x => !x 0] = (1, some ![true, false]) :=
  by decide +kernel

-- A contradiction in one bag rejects globally even when all the other bags are unconstrained.
example : solve (w := 2) [fun _ => true, fun _ => false, fun _ => true] = (0, none) :=
  by decide +kernel

-- For every path length, all-equal tapes have just two witnesses, despite 2^(m+1) candidates.
private theorem unique_extension (m : ℕ) (q : Fin 1 → Bool) :
    ((build (List.replicate m eqBit)).get q).1 = 1 := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ]
    rw [step]
    cases h : q 0 <;> simp [eqBit, Fin.snoc, ih, h]

example (m : ℕ) : (solve (List.replicate m eqBit)).1 = 2 ∧
    (build (List.replicate m eqBit)).slots = 2 * m := by
  constructor
  · change (∑ q, ((build (List.replicate m eqBit)).get q).1) = _
    simp [unique_extension]
  · simpa [Nat.mul_comm] using (resources (List.replicate m eqBit)).1
