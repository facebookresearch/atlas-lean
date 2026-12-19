/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.OneBitStretchReduction
import Mathlib.Tactic

/-! # Both signs of a graph-testing advantage

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.4.1, pp. 231–232. The test with a private enabling coin, its exact
advantages, and the fixed restrictions below are finite examples chosen here.
-/

open Cslib Cslib.Circuits Cslib.Circuits.Boolean OneBitStretchReduction Finset
open scoped BigOperators

-- Ignore the first wire (public seed); accept precisely when private coin and trial are true.
private def enabled : Circuit signature 3 1 :=
  ⟨.gate .empty ⟨.and, ![.input 1, .input 2]⟩, fun _ => .gate 0⟩

private def run (D : Circuit signature 3 1) (x u : BitString 1) (b : Bool) :=
  D.eval interpretation (Fin.snoc (Fin.append x u) b) 0

-- In positive orientation with target true, six of eight triples give correct predictions.
-- With target false, the same six triples succeed after reversing the orientation.
example : #{w : BitString 3 | (trialCircuit (n := 1) (c := 1) true enabled).eval
      interpretation w 0 = true} = 6 ∧
    #{w : BitString 3 | (trialCircuit (n := 1) (c := 1) false enabled).eval
      interpretation w 0 = false} = 6 := by decide

example (x : BitString 1) :
    (fixed enabled true true (fun _ : Fin 1 => true)).eval interpretation x 0 = true ∧
    (fixed enabled false true (fun _ : Fin 1 => true)).eval interpretation x 0 = false ∧
    (fixed (n := 1) enabled true true (fun _ : Fin 1 => true)).size = 3 ∧
    (fixed (n := 1) enabled false true (fun _ : Fin 1 => true)).size = 4 := by decide +revert

-- Predictor uses the OR of one seed and one private coin. It agrees with the seed on 3/4 of
-- draws. The associated equality test has five gates and accepts four of eight uniform triples.
private def orP : Circuit signature 2 1 :=
  ⟨.gate .empty ⟨.or, ![.input 0, .input 1]⟩, fun _ => .gate 0⟩

example : (fromPredictor true orP).size = 5 ∧
    #{w : BitString 3 | (fromPredictor true orP).eval interpretation w 0 = true} = 4 ∧
    #{w : BitString 2 | run (fromPredictor true orP) (fun _ => w 0) (fun _ => w 1) (w 0) = true}
      = 3 := by decide
