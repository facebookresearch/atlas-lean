/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.DumontThomasNumerationDumontThomasRepQuotientRemainderNeg
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Tests for the negative quotient–remainder theorem

On the constant two-sided word over a one-letter alphabet, the doubling substitution has
period one. The position $-2$ has a one-digit chain, so its quotient is $-1$. The position $-3$
has a two-digit chain whose leading digit is $0$, so its quotient is $-2$, represented by the
word $10$, as in two's complement.
-/

namespace MathlibExtTest.Combinatorics.Words.DumontThomasNumerationDumontThomasRepQuotientRemainderNeg

open MetaMathlibExt

private def double : Unit → List Unit := fun _ => [(), ()]

private theorem unitPoint : IsPeriodicPointWithGrowingSeed double (fun _ => ()) 1 := by
  have hgrow : Filter.Tendsto (fun k => (morphIterate double k [()]).length)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => ?_⟩
    have hlen (a : Unit) : (double a).length = 2 := rfl
    simpa [morphIterate_length_of_uniform hlen] using hk.trans (Nat.lt_two_pow_self (n := k)).le
  have hper : IsTwoSidedPeriodicPoint double (fun _ => ()) 1 :=
    IsTwoSidedPeriodicPoint.of_prefix_suffix le_rfl (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ _ _ => Subsingleton.elim _ _)
  refine IsPeriodicPointWithGrowingSeed.of_least_period
    (IsSubstitution.of_nonempty_images (fun _ => List.cons_ne_nil _ _) hgrow)
    hper ?_ hgrow hgrow
  intro q hq
  exact hq.one_le

-- A chain of exactly one period: the quotient is `-1`, represented by the word `1`.
example : IsDumontThomasRep double (fun _ => ()) 1 (-1) [1] := by
  let s : ℕ → List Unit × Unit := fun _ => ([], ())
  have hs : IsLetterAdmissibleSequence double () s 0 :=
    IsLetterAdmissibleSequence.of_top_prefix (isAdmissibleSequence_zero _ _) ⟨[()], rfl⟩
  have h := (dumontThomasRep_quotient_remainder_neg (η := double) (u := fun _ => ())
    (p := 1) (hu := unitPoint) (N := 2) (k := 1) (s := s) (hN := le_rfl)
    (hk := dvd_refl _) (hNk := by decide) (hs := hs) (htop := by decide)
    (hpre := by decide)).2.1
  simpa [s, morphIterate_zero] using h

private def threePath : ℕ → List Unit × Unit
  | 0 => ([()], ())
  | _ + 1 => ([], ())

private theorem three_admissible : IsLetterAdmissibleSequence double () threePath 1 := by
  refine IsLetterAdmissibleSequence.of_top_prefix (IsAdmissibleSequence.of_prefixes ?_)
    ⟨[()], rfl⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact ⟨[], rfl⟩

-- The position `-3`: the quotient is `-2` with representation `10`, the remainder is `1`.
example : (morphIterate double 1 [()])[1]? = some () ∧
    IsDumontThomasRep double (fun _ => ()) 1 (-2) [1, 0] ∧
    IsLetterAdmissibleSequence double () threePath 0 := by
  have h := dumontThomasRep_quotient_remainder_neg (η := double) (u := fun _ => ())
    (p := 1) (hu := unitPoint) (N := 3) (k := 2) (s := threePath) (hN := by decide)
    (hk := one_dvd 2) (hNk := by decide)
    (hs := three_admissible) (htop := by decide) (hpre := by decide)
  have hq : ((∑ j ∈ Finset.range (2 - 1), (morphIterate double j (threePath (j + 1)).1).length
      : ℕ) : ℤ) - ((morphIterate double (2 - 1) [()]).length : ℤ) = -2 := by decide
  have hr : ∑ j ∈ Finset.range 1, (morphIterate double j (threePath j).1).length = 1 := by
    decide
  have hw : (1 :: (List.range (2 - 1)).reverse.map fun j => (threePath (j + 1)).1.length) =
      [1, 0] := by decide
  rw [hq, hr, hw] at h
  exact h

end MathlibExtTest.Combinatorics.Words.DumontThomasNumerationDumontThomasRepQuotientRemainderNeg
