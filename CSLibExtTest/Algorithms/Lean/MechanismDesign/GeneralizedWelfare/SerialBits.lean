/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialBits
meta import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialBits

/-!
# Tests for the decision from a bit string

The worked instance (utilities `(0, 1)`, `(0, 3)`; objective `(2, 1)`, `(2, 3)`; uniform
prior; threshold `5 / 2`) as one bit string, and corrupted strings.
-/

namespace CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialBits

open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialRead
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialBits

/-- Binary digits of `k`, least significant first, with `fuel` bounding the recursion. -/
def nbAux : ℕ → ℕ → Bits
  | 0, _ => []
  | f + 1, k => if k = 0 then [] else (k % 2 == 1) :: nbAux f (k / 2)

/-- Binary encoding of `a / b` in sign-magnitude form. -/
def enc (a : ℤ) (b : ℕ) : BQ :=
  ((nbAux a.toNat a.toNat, nbAux (-a).toNat (-a).toNat), nbAux b b)

/-- The worked instance. -/
def sinst : SInstance :=
  ⟨[[enc 0 1, enc 1 1], [enc 0 1, enc 3 1]], [[enc 2 1, enc 1 1], [enc 2 1, enc 3 1]],
    [enc 1 2, enc 1 2], enc 5 2⟩

/-- Its code. -/
def w : List Bool := encodeInstance sinst 1 1

theorem sinst_wellFormed : sinst.WellFormed := by
  unfold SInstance.WellFormed Pos; decide +kernel

theorem sinst_shape : sinst.Shape 1 1 := by
  unfold SInstance.Shape; decide +kernel

#guard (decodeT w).ret.isSome
#guard (decideBitsT w).ret
#guard (decideBitsT w).ret == samdDecideG (sinst.toGInstance 1 1) 0
-- threshold 3
#guard !(decideBitsT (encodeInstance { sinst with threshold := enc 3 1 } 1 1)).ret
-- off the promise
#guard !(decideBitsT (encodeInstance
  { sinst with g := [[enc 2 1, enc 2 1], [enc 2 1, enc 5 1]], threshold := enc 0 1 } 1 1)).ret
-- the header declares three types: rejected
#guard (decodeT (encodeInstance sinst 2 1)).ret.isNone
#guard !(decideBitsT (encodeInstance sinst 2 1)).ret
-- a truncated or extended string: rejected
#guard (decodeT w.dropLast).ret.isNone
#guard (decodeT (w ++ [false])).ret.isNone
-- a zero denominator in the threshold: rejected
#guard (decodeT (encodeInstance { sinst with threshold := (([true], []), [false]) } 1 1)).ret.isNone
#guard sinst.inputBits ≤ w.length
#guard w.length == 128
#guard (decideBitsT w).time == 966
#guard w.length ≤ 8 * sinst.inputBits
#guard (decideBitsT w).time ≤ 3001 * (w.length + 2) ^ 5
#guard (mechanismBitsT w).time ≤ 201 * (w.length + 2) ^ 4
#guard ((mechanismBitsT w).ret.bind fun o => (decOutT 2 o).ret).map (fun p =>
  (p.1.map fun x => (x.1, qval x.2), p.2)) == some ([(0, 2), (1, 0)], [])

example : (decideBitsT w).ret = samdDecideG (sinst.toGInstance 1 1) 0 :=
  decideBitsT_encode sinst_shape sinst_wellFormed

example : (decideBitsT w).time ≤ 3001 * (w.length + 2) ^ 5 := decideBitsT_time_le w

/-- A negative weight is syntactically valid. Maximizing the unweighted row then need not
maximize the weighted score: the constant first outcome beats the threshold, but the row
maximizer does not. This is not a probability distribution. -/
private def signedInput : SInstance :=
  ⟨[[enc 0 1, enc 0 1]], [[enc 0 1, enc 1 1]], [enc (-1) 1], enc (-1) 2⟩

#guard (decodeT (encodeInstance signedInput 0 1)).ret.isSome
#guard !(decideBitsT (encodeInstance signedInput 0 1)).ret

example : (signedInput.toGInstance 0 1).SAMDYes := by
  refine ⟨⟨fun _ => 0, fun _ => 0⟩, ?_, ?_⟩
  · intro θ θ'; exact le_rfl
  · decide +kernel

end CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialBits
