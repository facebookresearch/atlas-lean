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

Raw tables with a zero denominator show why the correctness theorems assume `WellFormed`; the
two-record output shows that `decOutT` needs the record count; a padded instance and an empty
instance with many declared types separate the explicit cost bounds, which hold for every
instance, from the polynomial bounds, which need `Shape`.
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

/-! Raw tables with a zero denominator. `1 / 0` has Lean value `0`, but cross-multiplied
comparison and subtraction do not treat it as `0`. -/

/-- The binary rational `1 / 0`. -/
def oneOverZero : BQ := (([true], []), [false])

/-- One type, one outcome, zero tables, weight `1`, threshold `1 / 0`. -/
def zeroDenThreshold : SInstance := ⟨[[zeroQ]], [[zeroQ]], [enc 1 1], oneOverZero⟩

/-- Two types, one outcome; the utility of the second type is `1 / 0`, of value `0`. -/
def zeroDenUtility : SInstance :=
  ⟨[[zeroQ], [oneOverZero]], [[zeroQ], [zeroQ]], [enc 1 2, enc 1 2], zeroQ⟩

/-- One type, one outcome; the selected utility entry is `1 / 0`. -/
def zeroDenTransfer : SInstance := ⟨[[oneOverZero]], [[enc 1 1]], [enc 1 1], zeroQ⟩

/-- The comparison of `BitCost`, as an inequality between the values of the bit lists, for any
denominators. -/
private theorem leQT_ret_val (x y : BQ) : (leQT x y).ret = decide
    (val x.1.1 * val y.2 + val y.1.2 * val x.2 ≤ val y.1.1 * val x.2 + val x.1.2 * val y.2) := by
  simp [leQT, leB_ret, addC_val, mulB_val]

theorem qval_oneOverZero : qval oneOverZero = 0 := by decide +kernel

theorem not_wellFormed_zeroDenThreshold : ¬ zeroDenThreshold.WellFormed := by
  unfold SInstance.WellFormed Pos; decide +kernel

theorem shape_zeroDenThreshold : zeroDenThreshold.Shape 0 0 := by
  unfold SInstance.Shape; decide +kernel

/-- The rational instance meets the threshold `0`. -/
theorem samdDecideG_zeroDenThreshold :
    samdDecideG (zeroDenThreshold.toGInstance 0 0) 0 = true := by
  decide +kernel

/-- The serial comparison `1 / 0 ≤ 0 / 1` cross-multiplies to `1 ≤ 0` and rejects. -/
theorem serialDecideT_zeroDenThreshold : (serialDecideT zeroDenThreshold 0 0).ret = false := by
  have hw := (wsumLoopT_spec (k := 1) zeroQ (fun θ => readT zeroDenThreshold.prior θ)
    (fun θ => chosenValT zeroDenThreshold 0 θ) pos_zeroQ
    (fun θ => by rw [readT_ret]; exact pos_getD _ (by unfold Pos; decide +kernel) _)
    (fun θ => by simp [chosenValueT, rowT_ret, readT_ret, zeroDenThreshold, pos_zeroQ])).1
  simp only [Pos] at hw
  simp [serialDecideT, leQT_ret_val, oneOverZero, zeroDenThreshold]
  exact fun _ => Nat.pos_iff_ne_zero.mp hw

/-- Without `WellFormed`, `serialDecideT_ret` fails, already in the declared shape. -/
theorem serialDecideT_ne_samdDecideG_zeroDenThreshold :
    (serialDecideT zeroDenThreshold 0 0).ret ≠
      samdDecideG (zeroDenThreshold.toGInstance 0 0) 0 := by
  rw [serialDecideT_zeroDenThreshold, samdDecideG_zeroDenThreshold]; decide

/-- The rational instance satisfies the promise and has a nonmanipulable mechanism reaching the
threshold, yet the serial procedure answers `false`. -/
example : IsGeneralizedWelfare (zeroDenThreshold.toGInstance 0 0).u
    (zeroDenThreshold.toGInstance 0 0).g ∧ (zeroDenThreshold.toGInstance 0 0).SAMDYes :=
  (samdDecideG_eq_true_iff _ 0 (by decide +kernel)).mp samdDecideG_zeroDenThreshold

-- The promise holds for the rational values, but the serial check rejects.
#guard checkGeneralizedWelfare (zeroDenUtility.toGInstance 1 0).u
  (zeroDenUtility.toGInstance 1 0).g 0
#guard !(checkT zeroDenUtility 1 0).ret

-- A zero denominator in the selected utility entry gives the transfer a zero denominator: its
-- Lean value is `0`, not the payment `1 - 0 = 1`, and its code is not decoded.
#guard (gMechanism (zeroDenTransfer.toGInstance 0 0)).pay 0 == 1
#guard val (transferQ zeroDenTransfer 0 0).2 == 0
#guard qval (transferQ zeroDenTransfer 0 0) == 0
#guard (decOutT 1 (serialMechanismT zeroDenTransfer 0 0).ret).ret.isNone

/-! The output stream carries no record count. The worked output has two records, 25 and 30 bits
long. Told `k = 1`, the decoder returns the first record and leaves the second unread; told
`k = 3`, it fails. Told the right `k`, it returns both records and any suffix. -/

#guard (serialMechanismT sinst 1 1).ret.length == 55
#guard ((decOutT 1 (serialMechanismT sinst 1 1).ret).ret.map fun p =>
  (p.1.map fun x => (x.1, qval x.2), p.2.length)) == some ([(0, 2)], 30)
#guard (decOutT 3 (serialMechanismT sinst 1 1).ret).ret.isNone

example (rest : List Bool) : (decOutT 2 ((serialMechanismT sinst 1 1).ret ++ rest)).ret =
    some (List.ofFn fun θ : Fin 2 =>
      (((gMechanism (sinst.toGInstance 1 1)).outcome θ : ℕ), transferQ sinst 1 θ), rest) := by
  obtain ⟨h, hp⟩ := serialMechanismT_ret (n := 1) (m := 1) sinst_wellFormed
  rw [h]
  exact decOutT_enc _ (fun θ => (hp θ).1) rest

/-! Structural size and cost off the declared shape. -/

/-- The worked instance with 100 empty utility rows appended: not in the shape `1, 1`. -/
def padded : SInstance := { sinst with u := sinst.u ++ List.replicate 100 [] }

theorem inputBits_padded : padded.inputBits = 144 := by decide +kernel

theorem not_shape_padded : ¬ padded.Shape 1 1 := by unfold SInstance.Shape; decide +kernel

-- The padded rows are never read: the answer and the ticks are those of the worked instance,
-- within the explicit bound, which needs no shape.
#guard (serialDecideT padded 1 1).ret
#guard (serialDecideT padded 1 1).time == 885

example := serialDecideT_time_le_explicit (n := 1) (m := 1) padded

/-- Empty tables and no weights: structural size `2`, the size of the threshold `0 / 1`. -/
def empty : SInstance := ⟨[], [], [], zeroQ⟩

#guard empty.inputBits == 2

-- With 1000 declared types the construction exceeds `200 (S + 2)^4 = 51200` ticks, so
-- `serialMechanismT_time_le` needs `Shape`; the explicit bound still holds.
#guard (serialMechanismT empty 999 0).time > 200 * (empty.inputBits + 2) ^ 4
#guard (serialMechanismT empty 999 0).time ≤ 1000 * mechStepBound 0 empty.inputBits +
  1000 * (0 + 1 + transferCodeBound empty.inputBits)

example := serialMechanismT_time_le_explicit (n := 999) (m := 0) empty

-- At the second type the rational differences agree, but their raw comparison rejects.
example : qval (getQ2 zeroDenUtility.g 1 0) - qval (getQ2 zeroDenUtility.u 1 0) =
    qval (getQ2 zeroDenUtility.g 0 0) - qval (getQ2 zeroDenUtility.u 0 0) := by decide +kernel
#guard !(checkEntryT zeroDenUtility 1 0).ret

end CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialRead
