/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.NandEquality
import Mathlib.Data.Fin.VecNotation
meta import CSLibExt.Computability.Circuit.NandEquality
meta import Mathlib.Data.Fin.VecNotation

/-! # Native NAND equality tests -/

open Cslib.Circuits

private abbrev nandBit := fun (_ : Unit) (b : Fin 2 → Bool) => !(b 0 && b 1)

-- All pairs of two-bit words on the actual four input pins, independent of the specification.
#guard [false, true].all fun a => [false, true].all fun b => [false, true].all fun c =>
  [false, true].all fun d =>
    (Circuit.nandWordEquality 1).eval nandBit ![a,b,c,d] 0 == ((a == c) && (b == d))
#guard (Circuit.nandWordEquality 0).size == 5
#guard (Circuit.nandWordEquality 2).size == 19

-- Even at width one a gate supplies the output: copy a positive literal by double inversion.
#guard (Circuit.nandPatternEquality ![true]).size == 2
#guard (Circuit.nandPatternEquality ![true]).eval nandBit ![true] 0
#guard !(Circuit.nandPatternEquality ![true]).eval nandBit ![false] 0
#guard (Circuit.nandPatternEquality ![false]).size == 1
#guard (Circuit.nandPatternEquality ![false,false,false]).size == 7
#guard (Circuit.nandPatternEquality ![true,true,true]).size == 4
-- A mixed pattern distinguishes positions as well as the number of ones.
#guard (Circuit.nandPatternEquality ![false,true,false]).eval nandBit ![false,true,false] 0
#guard !(Circuit.nandPatternEquality ![false,true,false]).eval nandBit ![true,false,false] 0

example (k : ℕ) : 2 * (k + 1) ≤ (Circuit.nandWordEquality k).size :=
  Circuit.size_ge_of_nandWordEquality _ (Circuit.nandWordEquality_spec k).2

#print axioms Circuit.nandWordEquality_spec
#print axioms Circuit.size_ge_of_nandWordEquality
#print axioms Circuit.nandPatternEquality_spec
#print axioms Circuit.no_nullary_nand_output
