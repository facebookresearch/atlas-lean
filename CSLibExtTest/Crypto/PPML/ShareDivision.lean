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

The balanced residue `Int.bmod` reads the midpoint of an even modulus as negative, unlike Mathlib's
`ZMod.valMinAbs`; `rdiv` rounds negative quotients toward `-∞`, and for modulus zero divides the
absolute value; `corr` takes each of its three values; neither `corr` nor `C` is determined by the
shares' signs and remainders alone; and the remainder sum `A` reaches both ends of its range. A
worked instance checks every term of the identity.
-/

@[expose] public section

namespace Cslib.Crypto.PPML.ShareDivision

-- `n' = ⌈n / 2⌉` for an odd and an even modulus.
private theorem ceilHalf_seven_eight : ceilHalf 7 = 4 ∧ ceilHalf 8 = 4 := by decide

-- Modulo 8 the signed lift reads the midpoint 4 as -4, while `ZMod.valMinAbs` reads it as 4.
-- Modulo 7 the two readings agree: 3 reads as 3 and 4 as -3.
private theorem bmod_midpoint :
    Int.bmod ((4 : ZMod 8).val : ℤ) 8 = -4 ∧ ZMod.valMinAbs (4 : ZMod 8) = 4 ∧
      Int.bmod ((3 : ZMod 7).val : ℤ) 7 = 3 ∧ Int.bmod ((4 : ZMod 7).val : ℤ) 7 = -3 := by
  decide

-- Modulo 7, 6 reads as -1 and `rdiv 6 2 = idiv(-1, 2) = -1`, which is 6 (truncation toward zero
-- would give 0); 4 reads as -3 and `idiv(-3, 2) = -2`, which is 5; and `idiv(3, 2) = 1`.
private theorem rdiv_floor : rdiv (6 : ZMod 7) 2 = 6 ∧ rdiv (4 : ZMod 7) 2 = 5 ∧
    rdiv (3 : ZMod 7) 2 = 1 := by decide

-- For `n = 0`, `ZMod 0 = ℤ` and `x.val` is `x.natAbs`, so `rdiv x d` is the floor quotient of `|x|`
-- by `d`.
private theorem rdiv_modulus_zero (x : ZMod 0) (d : ℤ) : rdiv x d = (x.natAbs : ℤ).fdiv d := by
  simp only [rdiv, Int.bmod_zero]
  rfl

-- So `-3` and `3` give the same quotient by 2, `idiv(3, 2) = 1`, while signed floor division of
-- `-3` by 2 gives `-2`.
private theorem rdiv_modulus_zero_example :
    rdiv (-3 : ZMod 0) 2 = 1 ∧ rdiv (3 : ZMod 0) 2 = 1 ∧ (-3 : ℤ).fdiv 2 = -2 := by
  decide

-- Modulo 8 (`n' = 4`): 3 + 2 = 5 reads as negative from two nonnegative shares, 4 + 4 = 0 as
-- nonnegative from two negative shares, and 3 + 6 = 1 has shares of both signs.
private theorem corr_values : corr (5 : ZMod 8) 3 2 = -1 ∧ corr (0 : ZMod 8) 4 4 = 1 ∧
    corr (1 : ZMod 8) 3 6 = 0 := by decide

-- The first case: the signed lift of 5 is -3 = 3 + 2 + corr · 8.
private theorem bmod_corr :
    Int.bmod ((5 : ZMod 8).val : ℤ) 8 =
      Int.bmod ((3 : ZMod 8).val : ℤ) 8 + Int.bmod ((2 : ZMod 8).val : ℤ) 8 + (-1) * 8 := by
  decide

-- Modulo 16 with `d = 3`, the share pairs (1, 2) and (4, 5) have the same signs and the same
-- remainders modulo 3, and the same `B`, but 1 + 2 = 3 reads as nonnegative and 4 + 5 = 9 as
-- negative, so `corr` is 0 and -1 and `C` is 0 and 1.
private theorem corr_needs_sign_of_sum :
    negBit (1 : ZMod 16) = negBit (4 : ZMod 16) ∧ negBit (2 : ZMod 16) = negBit (5 : ZMod 16) ∧
      (1 : ZMod 16).val % 3 = (4 : ZMod 16).val % 3 ∧
      (2 : ZMod 16).val % 3 = (5 : ZMod 16).val % 3 ∧
      shareQuotients 3 (1 : ZMod 16) 2 = shareQuotients 3 (4 : ZMod 16) 5 ∧
      corr (3 : ZMod 16) 1 2 = 0 ∧ corr (9 : ZMod 16) 4 5 = -1 ∧
      comparisonCount 3 (3 : ZMod 16) 1 2 = 0 ∧ comparisonCount 3 (9 : ZMod 16) 4 5 = 1 := by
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

-- For `ℓ = 3` and `s = 1`, the shares 3 and 3 of 6 give `rdiv 3 2 = 1`, `corr = -1` (6 reads as
-- -2 from two nonnegative shares) and a carry of 1 from the low parts 1 + 1 = 2, so
-- 1 + 1 - 1 · 2 ^ 2 + 1 = 7 = `rdiv 6 2` in `ZMod 8`.
private theorem shift_worked_instance : rdiv (3 : ZMod (2 ^ 3)) ((2 : ℤ) ^ 1) = 1 ∧
    corr (6 : ZMod (2 ^ 3)) 3 3 = -1 ∧ (3 : ZMod (2 ^ 3)).val % 2 ^ 1 = 1 ∧
    rdiv (6 : ZMod (2 ^ 3)) ((2 : ℤ) ^ 1) = 7 := by decide

-- The power-of-two theorem at that instance.
private theorem shift_worked_instance_identity :
    rdiv (3 : ZMod (2 ^ 3)) ((2 : ℤ) ^ 1) + rdiv (3 : ZMod (2 ^ 3)) ((2 : ℤ) ^ 1) +
        ((corr (6 : ZMod (2 ^ 3)) 3 3 * (2 : ℤ) ^ (3 - 1) +
          (if 2 ^ 1 ≤ (3 : ZMod (2 ^ 3)).val % 2 ^ 1 + (3 : ZMod (2 ^ 3)).val % 2 ^ 1 then 1
            else 0) : ℤ) : ZMod (2 ^ 3)) =
      rdiv (6 : ZMod (2 ^ 3)) ((2 : ℤ) ^ 1) :=
  rdiv_pow_two_add_rdiv_pow_two_add_correction 3 1 (by decide) (by decide) 6 3 3 (by decide)

end Cslib.Crypto.PPML.ShareDivision
