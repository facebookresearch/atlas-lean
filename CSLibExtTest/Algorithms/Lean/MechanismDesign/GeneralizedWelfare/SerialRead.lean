/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialRead
meta import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialRead

/-!
# Tests for the serial-read procedure on the tables `u` and `g`

The worked instance: utilities `(0, 1)`, `(0, 3)`; objective `(2, 1)`, `(2, 3)`; uniform
prior; threshold `5 / 2`. Off the promise: objective `(2, 2)`, `(2, 5)`.
-/

namespace CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialRead

open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialRead

/-- Binary digits of `k`, least significant first, with `fuel` bounding the recursion. -/
def nbAux : ℕ → ℕ → Bits
  | 0, _ => []
  | f + 1, k => if k = 0 then [] else (k % 2 == 1) :: nbAux f (k / 2)

/-- Binary encoding of `a / b` in sign-magnitude form. -/
def enc (a : ℤ) (b : ℕ) : BQ :=
  ((nbAux a.toNat a.toNat, nbAux (-a).toNat (-a).toNat), nbAux b b)

/-- The worked instance, given by `u` and `g` only. -/
def sinst : SInstance :=
  ⟨[[enc 0 1, enc 1 1], [enc 0 1, enc 3 1]], [[enc 2 1, enc 1 1], [enc 2 1, enc 3 1]],
    [enc 1 2, enc 1 2], enc 5 2⟩

/-- Threshold `3`. -/
def sinstHigh : SInstance := { sinst with threshold := enc 3 1 }

/-- Off the promise. -/
def sinstBad : SInstance :=
  { sinst with g := [[enc 2 1, enc 2 1], [enc 2 1, enc 5 1]], threshold := enc 0 1 }

theorem sinst_wellFormed : sinst.WellFormed := by
  unfold SInstance.WellFormed Pos; decide +kernel

theorem sinst_shape : sinst.Shape 1 1 := by
  unfold SInstance.Shape; decide +kernel

/-! Serial reads walk to the right entry, and past the end return `0`. -/

#guard qval (readT [enc 1 2, enc 3 4, enc (-5) 6] 2).ret == -5 / 6
#guard qval (readT [enc 1 2] 7).ret == 0
#guard qval (read2T sinst.g 1 1).ret == 3
#guard (readT [enc 1 2, enc 3 4, enc (-5) 6] 2).time == bitsQ (enc 1 2) + bitsQ (enc 3 4) +
  bitsQ (enc (-5) 6)
#guard (eqQT (enc 1 2) (enc 2 4)).ret
#guard qval (subQT (enc 1 2) (enc 1 3)).ret == 1 / 6

/-! Decisions, on and off the promise. -/

#guard (serialDecideT sinst 1 1).ret
#guard !(serialDecideT sinstHigh 1 1).ret
#guard !(serialDecideT sinstBad 1 1).ret
#guard (checkT sinst 1 1).ret
#guard !(checkT sinstBad 1 1).ret
#guard (serialDecideT sinst 1 1).ret == samdDecideG (sinst.toGInstance 1 1) 0

/-! The mechanism, emitted as a bit string and decoded back: outcomes `0, 1`, transfers
`2, 0` recovered from the rows. -/

#guard ((decOutT 2 (serialMechanismT sinst 1 1).ret).ret.map fun p =>
  (p.1.map fun x => (x.1, qval x.2), p.2)) == some ([(0, 2), (1, 0)], [])

/-! Cost. -/

#guard sinst.inputBits == 44
#guard (serialDecideT sinst 1 1).time == 885
#guard (serialDecideT sinst 1 1).time ≤ 3000 * (sinst.inputBits + 2) ^ 5

example : (serialDecideT sinst 1 1).ret = samdDecideG (sinst.toGInstance 1 1) 0 :=
  serialDecideT_ret sinst_wellFormed

example : (serialDecideT sinst 1 1).time ≤ 3000 * (sinst.inputBits + 2) ^ 5 :=
  serialDecideT_time_le sinst sinst_shape

example : (serialMechanismT sinst 1 1).time ≤ 200 * (sinst.inputBits + 2) ^ 4 :=
  serialMechanismT_time_le sinst sinst_shape

end CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialRead
