/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TannerErasureCore
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Productive rounds and unique completion without a singleton

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5(2)–(3), pp. 161–162; the exercise studies distance and adversarial bit flips. The finite masks, round counts and algebraically identifiable stopping set here test the erasure-specific results.
-/

open InformationTheory.TannerPeeling Finset
private abbrev V := Fin 4
private abbrev bit := ZMod 2
private def E : Finset V := {0, 1, 2}
private def H : List (Finset V) := [{0, 3}, {1, 3}, {0, 1, 2}]
private def y : V → bit := ![0, 0, 1, 1]
private def x : V → bit := ![1, 1, 0, 1]
private def serial (_ : ℕ) (T : Finset V) : Finset V :=
  if h : (ready H T).Nonempty then {(ready H T).min' h} else ∅

-- Two bits can be recovered immediately. The last uses both new bits in the next round.
example : Valid H x := by unfold Valid; decide
example : ready H E = {0, 1} ∧ peel H (fun _ ↦ ready H) 3 E y = (∅, x, 2) ∧
    peel H serial 3 E y = (∅, x, 3) := by decide

-- The three erased columns give rows 110, 011, 111. The binary residual kernel is
-- trivial despite the absence of any singleton. The known fourth bit selects a coset.
private def G : List (Finset V) := [{0, 1, 3}, {1, 2, 3}, {0, 1, 2}]
example : core G E = E ∧ peel G (fun _ ↦ ready G) 3 E y = (E, y, 0) := by decide
example : ∀ z : V → bit, Valid G z → z 3 = 0 → z = 0 := by unfold Valid; decide
example : ∀ z : V → bit, Valid G z → z 3 = 1 → z = ![1, 0, 1, 1] := by unfold Valid; decide
example : Valid G ![1, 0, 1, 1] := by unfold Valid; decide
