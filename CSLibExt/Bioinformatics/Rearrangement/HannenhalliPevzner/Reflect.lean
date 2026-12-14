/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Tactic.Tauto

/-!
# Reflecting an interval of positions

A reversal of a signed permutation reflects the positions `a..b` of its unsigned image. This module
studies the reflection `rv a b` on natural numbers and its effect on the interleaving of chords,
that is, of pairs of positions.

The interleaving of two chords `{p, q}` and `{r, s}` is `Ovl p q r s`: exactly one of `r` and `s`
lies strictly between `p` and `q`. A chord has a *crossing* pair of ends for the reflected interval
when exactly one of its ends lies in `a..b` (`Cr`). The reflection complements the interleaving
of two chords exactly when both of them cross (`ovl_rv`); this is the combinatorial core of the
overlap graph of a signed permutation under a reversal, as in Facts 2 and 3 of the reference below,
whose proof is for the reversal of a gray edge; the statement for every reversal is derived here.

## References

* [A. Bergeron, *A very elementary presentation of the Hannenhalli–Pevzner theory*
  (Facts 2 and 3)][bergeron2001hp]
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

/-- The reflection of the positions `a..b` (`p ↦ a + b - p`), the identity outside. -/
def rv (a b p : ℕ) : ℕ := if a ≤ p ∧ p ≤ b then a + b - p else p

/-- The position `p` lies in the reflected interval `a..b`. -/
def Inn (a b p : ℕ) : Prop := a ≤ p ∧ p ≤ b

/-- The position `x` lies strictly between `p` and `q`. -/
def Btw (p q x : ℕ) : Prop := (p < x ∧ x < q) ∨ (q < x ∧ x < p)

/-- The chords `{p, q}` and `{r, s}` interleave: exactly one of `r` and `s` lies strictly between
`p` and `q`. -/
def Ovl (p q r s : ℕ) : Prop := ¬ (Btw p q r ↔ Btw p q s)

/-- The chord `{p, q}` crosses the interval `a..b`: exactly one of its ends lies in it. -/
def Cr (a b p q : ℕ) : Prop := ¬ (Inn a b p ↔ Inn a b q)

/-- Reflecting an interval twice is the identity. -/
theorem rv_rv (a b p : ℕ) : rv a b (rv a b p) = p := by
  unfold rv; split_ifs <;> omega

/-- A reflection of an interval with `a + b` odd changes the parity of the positions inside it. -/
theorem rv_mod_two (a b p : ℕ) (hab : (a + b) % 2 = 1) :
    rv a b p % 2 = if a ≤ p ∧ p ≤ b then (p + 1) % 2 else p % 2 := by
  unfold rv
  split_ifs <;> omega

/-- Reflection is injective. -/
theorem rv_injective (a b : ℕ) : Function.Injective (rv a b) := by
  intro x y h
  have := congrArg (rv a b) h
  rwa [rv_rv, rv_rv] at this

/-- Reflection keeps a position below `n` below `n` when the interval lies below `n`. -/
theorem rv_lt {a b p n : ℕ} (hb : b < n) (hp : p < n) : rv a b p < n := by
  unfold rv; split_ifs <;> omega

/-- Reflecting an interval changes whether a position lies strictly between two others exactly
when the position lies in the interval and exactly one of the two others does. -/
theorem btw_rv (a b p q x : ℕ) (hab : a ≤ b) (h1 : p ≠ x) (h2 : q ≠ x) :
    Btw (rv a b p) (rv a b q) (rv a b x) ↔
      (Btw p q x ↔ ¬ (Inn a b x ∧ Cr a b p q)) := by
  unfold Cr Inn Btw rv
  split_ifs <;> omega

/-- **Reflection complements the interleaving of crossing chords.** Two chords with four distinct
ends interleave after reflecting an interval exactly when they interleaved before, unless both
cross the interval, in which case exactly when they did not. -/
theorem ovl_rv (a b p q r s : ℕ) (hab : a ≤ b) (h3 : p ≠ r) (h4 : p ≠ s) (h5 : q ≠ r)
    (h6 : q ≠ s) :
    Ovl (rv a b p) (rv a b q) (rv a b r) (rv a b s) ↔
      (Ovl p q r s ↔ ¬ (Cr a b p q ∧ Cr a b r s)) := by
  unfold Ovl
  rw [btw_rv a b p q r hab h3 h5, btw_rv a b p q s hab h4 h6]
  unfold Cr
  by_cases hp : Inn a b p <;> by_cases hq : Inn a b q <;> by_cases hr : Inn a b r <;>
    by_cases hs : Inn a b s <;> by_cases hA : Btw p q r <;> by_cases hB : Btw p q s <;>
    simp [hp, hq, hr, hs, hA, hB]

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
