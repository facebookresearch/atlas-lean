/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.PositivePartitionedCNF

/-!
# Boundary cases for positive partitioned 2-CNF

Empty parts and isolated vertices still contribute their full set of truth assignments.
The rectangular matrix fixes the two parts rather than identifying equally numbered vertices.
-/

namespace Cslib.Databases.PositivePartitionedCNF.Tests

open MetaMathlibExt.BitstringEncoding

private def oneEdge : Fin 1 → Fin 1 → Bool := fun _ _ => true
private def matching : Fin 2 → Fin 2 → Bool := fun i j => i == j
private def star : Fin 1 → Fin 2 → Bool := fun _ _ => true

-- Three of the four valuations of distinct X₀, Y₀ satisfy X₀ ∨ Y₀.
example : count oneEdge = 3 := by decide +kernel
-- Components have independent choices; sharing a center gives five rather than nine.
example : count matching = 9 := by decide +kernel
example : count star = 5 := by decide +kernel
-- A single edge plus one isolated variable doubles the answer.
example : countEncoded (encode (fun (_ : Fin 1) (j : Fin 2) => j == 0)) = 6 := by
  rw [countEncoded_encode]
  decide +kernel
-- Empty rows do not lose the right part, and zero-width rows do not lose the left part.
example : countEncoded (encode (fun (_ : Fin 0) (_ : Fin 3) => false)) = 8 := by
  rw [countEncoded_encode]
  decide +kernel
example : countEncoded (encode (fun (_ : Fin 2) (_ : Fin 0) => false)) = 4 := by
  rw [countEncoded_encode]
  decide +kernel
example : countEncoded (encode (fun (_ : Fin 0) (_ : Fin 0) => false)) = 1 := by
  rw [countEncoded_encode]
  decide +kernel
-- No framing, a non-unary header, and a ragged matrix are each malformed.
example : countEncoded [] = 0 := by decide +kernel
example : countEncoded (bitEncode ([false], [[true]])) = 0 := by
  simp [countEncoded, bitDecode_bitEncode]
example : countEncoded (bitEncode ([true, true], [[true]])) = 0 := by
  simp [countEncoded, bitDecode_bitEncode]

end Cslib.Databases.PositivePartitionedCNF.Tests
