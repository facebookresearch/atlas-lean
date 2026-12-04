/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import MathlibExt.Computability.TuringMachine.Composition

/-! Regression tests for polynomial-time bitwise exclusive or. -/

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding.ZipXor

-- The exclusive or is as long as the shorter string.
example : List.zipWith xor [true, false, true] [true, true] = [false, true] := rfl

-- With `n` zeros in front of the second string, the first `n` bits of the first string stay.
example : List.zipWith xor [true, false, true] (List.replicate 2 false ++ [true]) =
    [true, false, false] := rfl

example : IsPolyTime fun p : List Bool × List Bool =>
    List.zipWith xor p.1 (List.replicate 2 false ++ p.2) :=
  isPolyTime_zipWith_xor_replicate 2

-- Composed with duplication: the exclusive or of a string with itself.
example : IsPolyTime fun x : List Bool => List.zipWith xor x x :=
  isPolyTime_dup.comp isPolyTime_zipWith_xor
