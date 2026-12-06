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

Off the declared shape, the structural size and the code length are not comparable: appended
empty utility rows raise the size without changing the code, and a larger declared dimension
lengthens the header alone. Raw tables with a zero denominator have no code the decoder accepts.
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

example : (decideBitsT w).ret = true :=
  (decideBitsT_eq_true_iff w).mpr ⟨sinst, 1, 1, rfl, sinst_shape, sinst_wellFormed,
    by decide +kernel⟩

-- every string is charged within the bound, accepted or not
#guard (decideBitsT w.dropLast).time ≤ 3001 * (w.dropLast.length + 2) ^ 5
#guard (decideBitsT []).time ≤ 3001 * 2 ^ 5

/-! Structural size against code length off the declared shape. -/

/-- The worked instance with 100 empty utility rows appended. -/
def padded : SInstance := { sinst with u := sinst.u ++ List.replicate 100 [] }

theorem not_shape_padded : ¬ padded.Shape 1 1 := by unfold SInstance.Shape; decide +kernel

/-- The empty rows emit no bits: the code is that of the worked instance. -/
theorem encodeInstance_padded : encodeInstance padded 1 1 = w := by decide +kernel

/-- The size rises from 44 to 144, while the code keeps its 128 bits. -/
theorem not_inputBits_le_length_padded :
    ¬ padded.inputBits ≤ (encodeInstance padded 1 1).length := by decide +kernel

/-- The decoder returns the worked instance, not the padded one. -/
example : (decodeT (encodeInstance padded 1 1)).ret = some (sinst, 1, 1) := by
  rw [encodeInstance_padded]; exact decodeT_encode sinst_shape sinst_wellFormed

theorem not_shape_header : ¬ sinst.Shape 1000 1 := by unfold SInstance.Shape; decide +kernel

/-- A header declaring 1001 types: the code has 1127 bits, more than `8 × 44 = 352`. -/
theorem not_length_le_inputBits_header :
    ¬ (encodeInstance sinst 1000 1).length ≤ 8 * sinst.inputBits := by decide +kernel

#guard (encodeInstance sinst 1000 1).length == 1127
#guard (decodeT (encodeInstance sinst 1000 1)).ret.isNone

/-! Raw tables with a zero denominator (`1 / 0`, of Lean value `0`): their codes are rejected. -/

/-- The binary rational `1 / 0`. -/
def oneOverZero : BQ := (([true], []), [false])

-- the threshold, a utility entry, and an objective entry
#guard (decodeT (encodeInstance ⟨[[zeroQ]], [[zeroQ]], [enc 1 1], oneOverZero⟩ 0 0)).ret.isNone
#guard (decodeT (encodeInstance ⟨[[oneOverZero]], [[enc 1 1]], [enc 1 1], zeroQ⟩ 0 0)).ret.isNone
#guard (decodeT (encodeInstance ⟨[[zeroQ]], [[oneOverZero]], [enc 1 1], zeroQ⟩ 0 0)).ret.isNone
#guard !(decideBitsT (encodeInstance ⟨[[zeroQ]], [[zeroQ]], [enc 1 1], oneOverZero⟩ 0 0)).ret

/-! The emitted mechanism carries no record count: told `k = 1`, the record decoder returns the
first record and leaves 30 bits unread. -/

#guard ((mechanismBitsT w).ret.bind fun o => (decOutT 1 o).ret).map (fun p =>
  (p.1.map fun x => (x.1, qval x.2), p.2.length)) == some ([(0, 2)], 30)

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

-- One extra empty row breaks shape but preserves both size inequalities.
example : let j : SInstance := { sinst with u := sinst.u ++ [[]] }
    ¬ j.Shape 1 1 ∧ j.inputBits = 45 ∧ encodeInstance j 1 1 = w ∧
      j.inputBits ≤ (encodeInstance j 1 1).length ∧
      (encodeInstance j 1 1).length ≤ 8 * j.inputBits := by
  dsimp only
  unfold SInstance.Shape
  decide +kernel

end CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialBits
