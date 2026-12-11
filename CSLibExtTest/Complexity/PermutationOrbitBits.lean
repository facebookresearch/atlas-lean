/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PermutationOrbitBits
import Mathlib.Tactic

/-! # A forward-only orbit and a collapsing non-permutation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.13(2), pp. 276–277. These short orbits and their
exact test counts are diagnostics supplied here; they are not claims of computational hardness.
-/

open PermutationOrbitBits Finset
open scoped BigOperators

private def turn : Equiv.Perm (Bool × Bool) where
  toFun x := (x.2, !x.1)
  invFun y := (!y.2, y.1)
  left_inv x := by simp
  right_inv y := by simp

private def alternatingEnds : List Bool → Bool
  | [a, _, c] => a != c
  | _ => false

-- All orbit triples pass; exactly four of eight uniform triples pass. The predictor starts at
-- the successor, not the uniform predecessor, and obtains the last two genuine bits directly.
example : (∀ x, (emit turn Prod.fst 3 x).1 = [x.1, x.2, !x.1]) ∧
    (∀ x, alternatingEnds (emit turn Prod.fst 3 x).1 = true) ∧
    #{w : Fin 3 → Bool | alternatingEnds (List.ofFn w) = true} = 4 := by decide

example : ∀ (x : Bool × Bool) (t : Bool),
    predict turn Prod.fst alternatingEnds [] 2 t true (turn x) =
      (x.1, [[t, x.2, !x.1]], 2, 1) ∧
    (predict turn Prod.fst (fun w => !alternatingEnds w) [] 2 t false (turn x)).1 = x.1 :=
  by decide

-- If the transition collapses both states to false, no predictor seeing its output can do
-- better than half on the original uniform bit, even with unrestricted Boolean advice functions.
-- But the second emitted bit is always false; only half of uniform pairs have that property.
private def endsFalse (w : List Bool) := w.getLast? == some false
private def collapse (_ : Bool) := false

example : (∀ A : Bool → Bool, #{x : Bool | A (collapse x) = x} = 1) ∧
    (∀ x, endsFalse (emit collapse id 2 x).1 = true) ∧
    #{w : Fin 2 → Bool | endsFalse (List.ofFn w) = true} = 2 := by decide

-- Last pivot needs no oracle queries to the permutation or predicate and still makes one test.
example : (predict turn Prod.fst alternatingEnds [true, false] 0 true true (false, false)).2 =
    ([[true, false, true]], 0, 0) := by decide
