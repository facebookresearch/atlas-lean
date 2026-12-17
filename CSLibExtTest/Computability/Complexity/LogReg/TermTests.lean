/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.Term
public meta import CSLibExt.Computability.Complexity.LogReg.Term

import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

/-! Tests for terms over a read-only input: values, loops, renaming, application, closed terms
and bounds.

The evaluator keeps loop accumulators as functions, so its running time grows exponentially with
the number of rounds; the tests use few rounds. -/

namespace Cslib.Complexity.LogReg.Tests

open Tm

#guard eval (add len (read (const 1)) : Tm 0) [true, false, true] ![] = 3
#guard eval (read (const 5) : Tm 0) [true] ![] = 2
#guard eval (sub (const 3) (const 5) : Tm 0) [] ![] = 0
#guard eval (half (const 7) : Tm 0) [] ![] = 3
#guard eval (ltb (v 0) (v 1) : Tm 2) [] ![2, 3] = 1
#guard eval (ltb (v 1) (v 0) : Tm 2) [] ![2, 3] = 0
#guard eval (ite (v 0) (const 4) (const 9) : Tm 1) [] ![0] = 9
#guard eval (ite (v 0) (const 4) (const 9) : Tm 1) [] ![5] = 4

/-- Three rounds doubling an accumulator started at `1`. -/
def dbl3 : Tm 0 := iter 1 (const 3) (fun _ => const 1) (fun _ => add (v 0) (v 0)) (v 0)

#guard eval dbl3 [] ![] = 8
#guard orbit (fun _ : Fin 1 => (const 1 : Tm 0)) (fun _ => add (v 0) (v 0)) [] ![] 2 0 = 4
#guard eval (rename Fin.succ (v 0 : Tm 1) : Tm 2) [] ![5, 6] = 6
#guard eval (app (add (v 0) (v 1)) ![len, const 2] : Tm 0) [true] ![] = 3
#guard eval (closed (len : Tm 0) : Tm 3) [true, true] ![7, 8, 9] = 2

/-- The doubling loop stays below `9`: its rounds compute `1 + 1`, `2 + 2` and `4 + 4`. -/
example : Bounded 9 [] dbl3 ![] := by
  refine ⟨by simp, fun _ => by simp, fun s hs j => ?_, ?_⟩
  · simp only [eval_const] at hs
    interval_cases s <;> simp [orbit_succ, orbit_zero]
  · simp [orbit_succ, orbit_zero]

/-- The doubling loop does not stay below `8`: its value is `8`. -/
example : ¬ Bounded 8 [] dbl3 ![] := fun h => by
  have := eval_lt h
  revert this
  decide

example : ¬ Bounded 3 [] (add (const 2) (const 1) : Tm 0) ![] := by simp

example (B n : ℕ) (x : List Bool) (t : Tm 0) (env : Fin n → ℕ)
    (h : Bounded B x t Fin.elim0) : Bounded B x (closed t) env :=
  (bounded_closed t x env).2 h

/-! Derived forms. -/

#guard eval (accV 1 : Tm (1 + 2)) [] ![5, 6, 7] = 7
#guard eval (letT (const 4) (add (v 0) (v 1)) : Tm 1) [] ![3] = 7
#guard eval (isSomeAt (v 0) : Tm 1) [] ![0] = 0
#guard eval (isSomeAt (v 0) : Tm 1) [] ![3] = 1
#guard eval bitT [true, false] ![0] = 1
#guard eval bitT [true, false] ![1] = 0
#guard eval bitT [true, false] ![5] = 0

example : eval (ltb (v 0) (v 1) : Tm 2) [] ![2, 3] = (decide (2 < 3)).toNat := by
  rw [eval_ltb_bool]; decide

example (x : List Bool) : Bounded 5 x (letT (const 4) (v 0) : Tm 0) ![] :=
  bounded_letT (by simp) (by simp)

example (x : List Bool) : Bounded 5 x (isSomeAt (const 4) : Tm 0) ![] :=
  bounded_isSomeAt (by simp) (by decide)

example : Bounded 3 [true] bitT ![0] := bounded_bitT (by simp) (by decide)

/-- The branch on `1 < 2` takes its first branch, so the other one may be unbounded. -/
example (x : List Bool) :
    Bounded 4 x (ite (ltb (const 1) (const 2)) (const 3) (const 9) : Tm 0) ![] :=
  bounded_ite_ltb (by simp) (by simp) (by decide) (fun _ => by simp)
    (fun h => absurd (by simp) h)

end Cslib.Complexity.LogReg.Tests

#print axioms Cslib.Complexity.LogReg.Tm.eval_lt
#print axioms Cslib.Complexity.LogReg.Tm.bounded_rename
#print axioms Cslib.Complexity.LogReg.Tm.bounded_app
#print axioms Cslib.Complexity.LogReg.Tm.bounded_closed
#print axioms Cslib.Complexity.LogReg.Tm.bounded_letT
#print axioms Cslib.Complexity.LogReg.Tm.bounded_ite_ltb
#print axioms Cslib.Complexity.LogReg.Tm.eval_bitT
#print axioms Cslib.Complexity.LogReg.Tm.bounded_bitT
