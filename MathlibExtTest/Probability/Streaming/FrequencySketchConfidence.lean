/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Streaming.FrequencySketchConfidence
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Merged signed chunks and exact integer median

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(3)–(4), p. 76; the fixed seeds below test the readout and signed extension. They are not asserted to satisfy the random seed hypotheses.
-/

open MathlibExt.Probability.Streaming.AMS.Confidence
private def hashBit (s i : Bool) := !(s && i)
private def bank (p : Fin 3 × Fin 2) : Bool :=
  ![![false,false], ![false,true], ![true,true]] p.1 p.2
private def first : List (Bool × ℤ) := [(false, 4), (true, -1)]
private def last : List (Bool × ℤ) := [(false, -1)]
private def state := run hashBit bank 0 (first ++ last)

-- The net frequencies are 3 and -1; the total absolute traffic is 6, not 2 or 4.
-- The fixed rows produce sums of squares 8,20,32, giving the exact readout 20/2.
private lemma nums : (fun g ↦ numerator (fun j ↦ state (g,j))) = ![8, 20, 32] := by decide
example : readout state = 10 := by
  rw [readout, nums, middle, List.mergeSort_eq_insertionSort]
  norm_num [List.ofFn_succ]
example : moment (first ++ last) = 10 := by norm_num [moment, net, first, last, Fintype.sum_bool]
example : state (1,1) = run hashBit bank 0 first (1,1) + run hashBit bank 0 last (1,1) :=
  (invariant hashBit bank first last 0 (1,1)).2

-- Upper middle, not arithmetic midpoint. Cancellation is exact even after a large prefix.
example : middle ![32, 8] = 32 := by
  rw [middle, List.mergeSort_eq_insertionSort]; norm_num [List.ofFn_succ]
example (k : ℕ) : run hashBit (fun _ : Unit ↦ true) 0 [(true, (k:ℤ)), (true, -k)] () = 0 := by
  simp [run, hashBit]
