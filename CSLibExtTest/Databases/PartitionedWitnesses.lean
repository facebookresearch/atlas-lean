/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.PartitionedWitnesses

/-! # Framed inputs and canonical witness padding -/

open Cslib.Databases.PositivePartitionedCNF MetaMathlibExt.BitstringEncoding

namespace PartitionedWitnessTests

private def edge := encode (m := 1) (n := 1) (fun _ _ => true)

private def padded (x w : List Bool) := w ++ List.replicate (x.length - w.length) false

-- A clause accepts either endpoint, but not two false endpoints.
example : checkWitness (edge, padded edge [true, false]) = true := by decide
example : checkWitness (edge, padded edge [false, true]) = true := by decide
example : checkWitness (edge, padded edge [false, false]) = false := by decide

-- Extra true bits would duplicate the same satisfying assignment; short strings fail too.
example : checkWitness (edge, padded edge [true, false, true]) = false := by decide
example : checkWitness (edge, [true, false]) = false := by decide

-- Empty parts do not remove the choices on the other side.
example : let x := encode (m := 0) (n := 2) (fun _ _ => false)
    checkWitness (x, padded x [true, true]) = true := by decide
example : let x := encode (m := 2) (n := 0) (fun _ _ => false)
    checkWitness (x, padded x [false, true]) = true := by decide
example : checkWitness ([false], [false]) = true := by decide

-- Truncation, a non-unary header and a ragged matrix are rejected.
example : checkWitness ([true], [false]) = false := by decide
example : let x := bitEncode ([false], ([] : List (List Bool)))
    checkWitness (x, padded x []) = false := by decide
example : let x := bitEncode ([true], [[true], []])
    checkWitness (x, padded x [true, true, true]) = false := by decide

end PartitionedWitnessTests
