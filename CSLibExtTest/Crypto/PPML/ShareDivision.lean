/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PPML.ShareDivision
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Examples of the exact division of two additive shares

The midpoint of an even modulus reads as negative, unlike in Mathlib's `ZMod.valMinAbs`; `rdiv`
rounds negative quotients toward `-∞`; `corr` takes each of its three values; and the remainder sum
`A` reaches both ends of its range. A worked instance checks every term of the identity.
-/

@[expose] public section

namespace Cslib.Crypto.PPML.ShareDivision

-- `n' = ⌈n / 2⌉` for an odd and an even modulus.
private theorem ceilHalf_seven_eight : ceilHalf 7 = 4 ∧ ceilHalf 8 = 4 := by decide

-- Modulo 8 the midpoint 4 reads as -4, while `ZMod.valMinAbs` reads it as 4. Modulo 7 the two
-- readings agree: 3 reads as 3 and 4 as -3.
private theorem signedLift_midpoint :
    signedLift (4 : ZMod 8) = -4 ∧ ZMod.valMinAbs (4 : ZMod 8) = 4 ∧
      signedLift (3 : ZMod 7) = 3 ∧ signedLift (4 : ZMod 7) = -3 := by
  decide

-- Modulo 7, 6 reads as -1 and `rdiv 6 2 = idiv(-1, 2) = -1`, which is 6 (truncation toward zero
-- would give 0); 4 reads as -3 and `idiv(-3, 2) = -2`, which is 5; and `idiv(3, 2) = 1`.
private theorem rdiv_floor : rdiv (6 : ZMod 7) 2 = 6 ∧ rdiv (4 : ZMod 7) 2 = 5 ∧
    rdiv (3 : ZMod 7) 2 = 1 := by decide

-- Modulo 8 (`n' = 4`): 3 + 2 = 5 reads as negative from two nonnegative shares, 4 + 4 = 0 as
-- nonnegative from two negative shares, and 3 + 6 = 1 has shares of both signs.
private theorem corr_values : corr (5 : ZMod 8) 3 2 = -1 ∧ corr (0 : ZMod 8) 4 4 = 1 ∧
    corr (1 : ZMod 8) 3 6 = 0 := by decide

-- The first case: the signed lift of 5 is -3 = 3 + 2 + corr · 8.
private theorem signedLift_corr :
    signedLift (5 : ZMod 8) = signedLift (3 : ZMod 8) + signedLift (2 : ZMod 8) + (-1) * 8 := by
  decide

-- `A = -2d + 2`: modulo 8 with `d = 3` (`n⁰ = 2`), the shares 6 and 6 have remainders 0 and read as
-- negative, and 6 + 6 = 4 too, so `corr = 0` and `A = -4`, `C = 3`, `idiv(A, 3) = -2 = 1 - C`.
private theorem remainderSum_lower : remainderSum 3 (4 : ZMod 8) 6 6 = -4 ∧
    comparisonCount 3 (4 : ZMod 8) 6 6 = 3 := by decide

-- `A = 2d - 2`: modulo 11 with `d = 3`, the shares 2 and 2 and their sum 4 read as nonnegative,
-- so `A = 2 + 2 = 4` and `C = 0`.
private theorem remainderSum_upper : remainderSum 3 (4 : ZMod 11) 2 2 = 4 ∧
    comparisonCount 3 (4 : ZMod 11) 2 2 = 0 := by decide

-- Modulo 7 with `d = 3` (`n¹ = 2`, `n⁰ = 1`), the shares 5 and 6 of 4 give
-- `rdiv 5 3 = rdiv 6 3 = 6`, `corr = 0`, `B = idiv(1, 3) + idiv(-1, 3) = -1` and `C = 1`, so the
-- correction is 1 and 6 + 6 + 1 = 6 = `rdiv 4 3` in `ZMod 7`.
private theorem worked_instance : rdiv (5 : ZMod 7) 3 = 6 ∧ rdiv (6 : ZMod 7) 3 = 6 ∧
    corr (4 : ZMod 7) 5 6 = 0 ∧ shareQuotients 3 (5 : ZMod 7) 6 = -1 ∧
    comparisonCount 3 (4 : ZMod 7) 5 6 = 1 ∧ rdiv (4 : ZMod 7) 3 = 6 := by decide

-- The theorem at that instance.
private theorem worked_instance_identity :
    rdiv (5 : ZMod 7) 3 + rdiv (6 : ZMod 7) 3 +
        ((corr (4 : ZMod 7) 5 6 * ((7 : ℤ) / 3) + 1 - comparisonCount 3 (4 : ZMod 7) 5 6 -
          shareQuotients 3 (5 : ZMod 7) 6 : ℤ) : ZMod 7) = rdiv (4 : ZMod 7) 3 :=
  rdiv_add_rdiv_add_correction (by decide) (by decide) (by decide)

end Cslib.Crypto.PPML.ShareDivision
