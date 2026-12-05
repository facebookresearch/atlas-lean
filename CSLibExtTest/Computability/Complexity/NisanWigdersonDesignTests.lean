/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigdersonDesign

/-!
# Tests: greedy combinatorial designs

Concrete checks with independently computed outputs: the block of a mask reads its low bits,
the greedy search takes masks in increasing order and stops at the size cap, a design needs the
block size and the pairwise bound at distinct indices, and the encoding keeps block boundaries
even over an empty universe.
-/

@[expose] public section

namespace Cslib.NisanWigdersonDesign.Tests

set_option autoImplicit false

open Cslib.NisanWigdersonDesign Computability

/-- Mask `5 = 0b101` on three points selects indices `0` and `2`. -/
example : blockFromMask 3 5 = {0, 2} := by decide

/-- Bits above position `ℓ` are ignored: mask `9 = 0b1001` on three points selects index `0`. -/
example : blockFromMask 3 9 = {0} := by decide

/-- With `ℓ = 3`, `n = 1` and `a = 10`, the singleton masks `1`, `2`, `4` are all accepted, and
the cap `Nat.nthRoot 10 (2 ^ 10) = 2` keeps the first two, masks `1` then `2`, not mask `4`. -/
example : greedyDesign 3 1 10 = [{0}, {1}] := by decide +kernel

/-- With `ℓ = 3`, `n = 2` and `a = 0`, mask `3 = {0, 1}` is accepted and every later pair meets
it, so only one block is accepted although the cap is `Nat.nthRoot 10 1 = 1`. -/
example : greedyDesign 3 2 0 = [{0, 1}] := by decide +kernel

/-- No block has more elements than the universe, so `n > ℓ` gives the empty list. -/
example : greedyDesign 2 3 10 = [] := by decide +kernel

/-- Two pairs meeting in one point form a `(3, 2, 1)`-design. -/
example : IsDesign 3 2 1 [{0, 1}, {1, 2}] := by decide

/-- The same pair at two indices meets itself in two points, so it is not a `(3, 2, 1)`-design,
although it has the same length. -/
example : ¬ IsDesign 3 2 1 [{0, 1}, {0, 1}] := by decide

/-- A block of the wrong size is not allowed. -/
example : ¬ IsDesign 3 2 1 [{0, 1}, {2}] := by decide

/-- The empty list encodes to no symbol. -/
example : encodeDesign 0 [] = [] := by decide

/-- One empty block over the empty universe still encodes to a bracket pair. -/
example : encodeDesign 0 [∅] = [Γ'.bra, Γ'.ket] := by decide

/-- Blocks are encoded in order, with one membership bit per point. -/
example : encodeDesign 2 [{0}, {1}] =
    [Γ'.bra, Γ'.bit true, Γ'.bit false, Γ'.ket, Γ'.bra, Γ'.bit false, Γ'.bit true, Γ'.ket] := by
  decide

/-- Three blocks over two points take `3 * (2 + 2)` symbols. -/
example : (encodeDesign 2 [{0}, {1}, ∅]).length = 12 := by
  rw [length_encodeDesign]
  rfl

end Cslib.NisanWigdersonDesign.Tests
