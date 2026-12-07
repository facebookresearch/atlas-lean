/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RelativePositionBinaryWordsRelativePositionEventuallyEqLinear
import Mathlib.Tactic.NormNum

/-!
# Tests for eventually linear relative position functions

Corollaries with slope two cover repeated deletion, a nonempty equilibrious prefix,
the zero shift, and the corrected substitution with remainder zero.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Proposition 65
  (`jis-2025-25.1.5-prop-65`).
-/

namespace MathlibExtTest.Combinatorics.RelativePositionBinaryWordsRelativePositionEventuallyEqLinear

open MetaMathlibExt

example (w : ℕ → Bool)
    (hw : IsSubstitutionImage (fun x : Bool => if x then [true, false, true] else [true]) w w)
    (hw0 : w 0 = true) :
    ∀ᶠ n in Filter.atTop, relativePosition (deletion^[2] w) n = 2 * n + 3 := by
  have h := (relativePosition_eventually_eq_linear 2 1 (by norm_num) (by norm_num)
    2 3 (by norm_num) w (by simpa using hw) hw0).1 (by norm_num)
  simpa [sub_eq_add_neg] using h

example (w : ℕ → Bool)
    (hw : IsSubstitutionImage (fun x : Bool => if x then [true, false, true] else [true]) w w)
    (hw0 : w 0 = true) :
    ∀ᶠ n in Filter.atTop,
      relativePosition ([true, true, false, false] ++ₛ w) n = 2 * n - 5 := by
  have h := (relativePosition_eventually_eq_linear 2 1 (by norm_num) (by norm_num)
    (-2) (-5) (by norm_num) w (by simpa using hw) hw0).2 (by norm_num)
    [true, true, false, false] (by decide) (by decide)
  simpa [sub_eq_add_neg] using h

example (w : ℕ → Bool)
    (hw : IsSubstitutionImage (fun x : Bool => if x then [true, false, true] else [true]) w w)
    (hw0 : w 0 = true) :
    ∀ᶠ n in Filter.atTop, relativePosition w n = 2 * n - 1 := by
  have h := (relativePosition_eventually_eq_linear 2 1 (by norm_num) (by norm_num)
    0 (-1) (by norm_num) w (by simpa using hw) hw0).1 (by norm_num)
  simpa [sub_eq_add_neg] using h

example (w : ℕ → Bool)
    (hw : IsSubstitutionImage (fun x : Bool => if x then [true, true, false] else [true]) w w)
    (hw0 : w 0 = true) :
    ∀ᶠ n in Filter.atTop, relativePosition (deletion w) n = 2 * n + 2 := by
  have h := (relativePosition_eventually_eq_linear 2 0 (by norm_num) (by norm_num)
    1 2 (by norm_num) w (by simpa using hw) hw0).1 (by norm_num)
  simpa [sub_eq_add_neg] using h

end MathlibExtTest.Combinatorics.RelativePositionBinaryWordsRelativePositionEventuallyEqLinear
