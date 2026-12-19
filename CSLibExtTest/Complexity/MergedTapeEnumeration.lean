/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.MergedTapeEnumeration
import Mathlib.Tactic

/-! # Stopping cylinders and two-state parity layers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.1, Proposition 3.3, p. 52. These finite branching programs test the
merged evaluator and its charges; they are examples supplied here, not examples in the source.
-/

open MergedTapeEnumeration Finset

-- Start by asking a bit. False accepts immediately at the next state. True asks one more
-- bit and then halts with that bit. The third bit is never read. There are two accepting
-- terminal visits but six accepting full tapes: four plus two, not two.
private def early : Program 1 3 :=
  .layer #v[.ask 0 1] (.layer #v[.halt true, .ask 0 1]
    (.layer #v[.halt false, .halt true] (.last #v[false])))

example : early.sweep.mass = 8 ∧ early.sweep.cells[0] = 6 ∧ early.sweep.adds = 2 ∧
    early.sweep.writes = 6 ∧ early.sweep.peak = 4 ∧
    #{t | (early.run 0 t).1 = true} = 6 := by decide +kernel

example : ∀ t : Fin 3 → Bool, early.run 0 t = (if t 0 then (t 1, 2) else (true, 1)) := by decide

-- Parallel edge labels both count, including when they point to exactly the same state.
example : let p : Program 1 2 := .layer #v[.ask 0 0] (.layer #v[.halt true] (.last #v[false]))
    p.sweep.cells[0] = 4 ∧ p.sweep.adds = 1 ∧ p.sweep.writes = 3 := by decide

private def row : Vector (Node 2) 2 := #v[.ask 0 1, .ask 1 0]
private def parity : (m : ℕ) → Program 2 m
  | 0 => .last #v[false, true]
  | m + 1 => .layer row (parity m)

-- For arbitrary positive depth there are 2^(m + 1) full labelled paths from either start,
-- with 2^m accepted. Two states per layer suffice, and the peak counter frontier is four.
private theorem family (m : ℕ) :
    (∀ q : Fin 2, (parity (m + 1)).sweep.cells[q] = 2 ^ m) ∧
    (parity (m + 1)).sweep.writes = 2 * (m + 2) ∧ (parity (m + 1)).sweep.adds = 2 * (m + 1) ∧
    (parity (m + 1)).sweep.peak = 4 := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    obtain ⟨hc, hw, ha, hp⟩ := layer_spec row (parity (m + 1))
    change (∀ q : Fin 2, (Program.layer row (parity (m + 1))).sweep.cells[q] = _) ∧ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q; rw [hc]; fin_cases q <;> simp [row, Node.step, ih.1, pow_succ, Nat.mul_two]
    · change (Program.layer row (parity (m + 1))).sweep.writes = _; rw [hw, ih.2.1]; omega
    · change (Program.layer row (parity (m + 1))).sweep.adds = _; rw [ha, ih.2.2.1]; rfl
    · change (Program.layer row (parity (m + 1))).sweep.peak = _; rw [hp, ih.2.2.2]; rfl

example : (parity 40).sweep.cells[0] = 2 ^ 39 := (family 39).1 0
