/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost
meta import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost
import Mathlib.Tactic.FinCases

/-!
# Tests for the bit-level cost of the generalized-welfare mechanism

The worked instance of the `GeneralizedWelfare` tests, encoded in binary: utilities `(0, 1)`
and `(0, 3)`, silent-agent values `(2, 0)`, uniform prior, threshold `5 / 2` (or `3`).
-/

namespace CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost

open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost

/-- Binary digits of `k`, least significant first, with `fuel` bounding the recursion. -/
def nbAux : ℕ → ℕ → Bits
  | 0, _ => []
  | f + 1, k => if k = 0 then [] else (k % 2 == 1) :: nbAux f (k / 2)

/-- Binary digits of `k`, least significant first, without leading zeros. -/
def nb (k : ℕ) : Bits := nbAux k k

/-- Binary encoding of `a / b` in sign-magnitude form. -/
def enc (a : ℤ) (b : ℕ) : BQ :=
  ((nb a.toNat, nb (-a).toNat), nb b)

/-! Primitive arithmetic. -/

#guard val (addC (nb 13) (nb 7) false).ret == 20
#guard val (addC (nb 13) [] true).ret == 14
#guard val (mulB (nb 13) (nb 7)).ret == 91
#guard val (mulB [] (nb 7)).ret == 0
#guard (leB (nb 6) (nb 9)).ret
#guard !(leB (nb 9) (nb 6)).ret
#guard (leB (nb 9) (false :: false :: nb 9 ++ [false])).ret
#guard (addC (nb 13) (nb 7) false).time == 4
#guard qval (addQT (enc 1 2) (enc (-1) 3)).ret == 1 / 6
#guard qval (mulQT (enc (-2) 3) (enc 3 4)).ret == -1 / 2
#guard (leQT (enc 1 3) (enc 2 6)).ret
#guard !(ltQT (enc 1 3) (enc 2 6)).ret
#guard (ltQT (enc (-1) 2) (enc 0 1)).ret

/-! The instance. -/

/-- The worked instance in binary, threshold `5 / 2`. -/
def binst : BInstance 2 1 :=
  ⟨![![enc 0 1, enc 1 1], ![enc 0 1, enc 3 1]], ![enc 2 1, enc 0 1],
    ![enc 1 2, enc 1 2], enc 5 2⟩

/-- The same tables with threshold `3`. -/
def binstHigh : BInstance 2 1 :=
  { binst with threshold := enc 3 1 }

theorem binst_wellFormed : binst.WellFormed := by
  unfold BInstance.WellFormed Pos; decide +kernel

theorem binstHigh_wellFormed : binstHigh.WellFormed := by
  unfold BInstance.WellFormed Pos; decide +kernel

#guard (bitDecideT binst).ret
#guard !(bitDecideT binstHigh).ret
#guard (bitDecideT binst).ret == samdDecide binst.toInstance
#guard (bitDecideT binstHigh).ret == samdDecide binstHigh.toInstance
#guard ((bitMechanismT binst).ret 0).1 == 0
#guard ((bitMechanismT binst).ret 1).1 == 1
#guard qval ((bitMechanismT binst).ret 0).2 == 2
#guard (bitDecideT binst).time ≤ 14000 * (binst.inputBits + 1) ^ 5
#guard binst.inputBits == 31
#guard (bitDecideT binst).time == 419

/-- The proved correctness theorem, applied. -/
example : (bitDecideT binst).ret = samdDecide binst.toInstance :=
  bitDecideT_ret binst binst_wellFormed

/-- The proved polynomial bound, applied. -/
example : (bitDecideT binst).time ≤ 14000 * (binst.inputBits + 1) ^ 5 :=
  bitDecideT_time_le_inputBits binst binst_wellFormed

/-- No mechanism reaches expected objective `3` on the rational instance denoted by the high
binary instance (the `#guard` above checks that the bit level agrees). -/
example : ¬ SAMDYes binstHigh.toInstance := fun h => by
  have hp : ∀ θ, 0 ≤ binstHigh.toInstance.prior θ := by
    intro θ; fin_cases θ <;> decide +kernel
  have := (samdDecide_eq_true_iff binstHigh.toInstance hp).mpr h
  revert this
  decide +kernel

/-! ### Rational semantics needs positive denominators -/

/-- The binary rational `1 / 0`, whose value is `0` (division by zero in `ℚ`). -/
private def oneOverZero : BQ := (([true], []), [])

/-- With a zero denominator, `addQT` does not denote the sum: `1/0 + 1/1` returns a zero
denominator and denotes `0`, while `qval (1/0) + qval (1/1) = 1`. -/
example : qval (addQT oneOverZero (enc 1 1)).ret = 0 ∧
    qval oneOverZero + qval (enc 1 1) = 1 ∧ ¬ Pos (addQT oneOverZero (enc 1 1)).ret := by
  refine ⟨?_, ?_, ?_⟩
  · simp [addQT, oneOverZero, enc, nb, nbAux, qval, zval, mulB_val, addC_val]
  · simp [oneOverZero, enc, nb, nbAux, qval, zval]
  · rw [Pos, addQT_den]; simp [oneOverZero]

/-- One type, one outcome, zero utility and silent value, unit prior, threshold `1/0`. -/
private def zeroThreshold : BInstance 1 0 :=
  ⟨![![enc 0 1]], ![enc 0 1], ![enc 1 1], oneOverZero⟩

/-- The instance is not well formed. Its denoted threshold is `0`, so the denoted rational
problem is a yes-instance, but the raw cross-multiplied comparison answers `false` (the two
`#guard`s below). The well-formedness hypothesis of `bitDecideT_ret` and `bitDecideT_eq_true_iff`
is needed. -/
example : ¬ zeroThreshold.WellFormed := fun h => by
  have := h.2.2.2
  simp [Pos, zeroThreshold, oneOverZero] at this

#guard !(bitDecideT zeroThreshold).ret
#guard samdDecide zeroThreshold.toInstance

/-! ### Maximum entry length and the explicit bound -/

/-- Every bit list of every entry of `binst` has length at most `3`. -/
private theorem binst_lenLe_three : binst.LenLe 3 := by
  unfold BInstance.LenLe; decide +kernel

/-- Some entry of `binst` has a bit list of length `3` (the threshold numerator `5 = 101`). -/
example : ¬ binst.LenLe 2 := by
  unfold BInstance.LenLe; decide +kernel

/-- The explicit bound with `n = 2`, `m = 1` and `B = 3`. -/
example : (bitDecideT binst).time ≤
    2 * ((1 + 1) * opBound 3 + 1 * opBound (3 * 3 + 1)) +
      2 * (opBound (3 * 3 + 1) + opBound (1 + 2 * (6 * (3 * 3 + 1) + 3))) +
        opBound (1 + (2 + 1) * (6 * (3 * 3 + 1) + 3)) :=
  bitDecideT_time_le binst binst_wellFormed 3 binst_lenLe_three

/-- That bound evaluates to `1186549`; the observed cost is `419` (checked above). -/
example : 2 * ((1 + 1) * opBound 3 + 1 * opBound (3 * 3 + 1)) +
      2 * (opBound (3 * 3 + 1) + opBound (1 + 2 * (6 * (3 * 3 + 1) + 3))) +
        opBound (1 + (2 + 1) * (6 * (3 * 3 + 1) + 3)) = 1186549 := by
  decide +kernel

#guard (bitMechanismT binst).time ≤ 2 * ((1 + 1) * opBound 3 + 1 * opBound (3 * 3 + 1))

end CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost
