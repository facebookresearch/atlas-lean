/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.NicomacheanTranslationsNicomacheanAlphaPosIntRootIff

/-! # Tests for positive integer roots of the Nicomachean factor for `s = 1, 2` -/

namespace MathlibExtTest.NumberTheory.NicomacheanTranslationsNicomacheanAlphaPosIntRootIff

open MetaMathlibExt

-- For `s = 1` and `n = 6`, `2 * 6^2 = 8 * 9`, so a positive integral root exists.
example : ∃ h : ℕ, 0 < h ∧ nicomacheanAlpha 6 1 h = 0 :=
  (nicomacheanAlpha_posIntRoot_iff (show 1 ≤ 6 by decide)).1.mpr ⟨8, by decide⟩

-- For `s = 1` and `n = 6`, the root `h = 9` witnesses that `2 * 6^2` is pronic.
example : ∃ k : ℕ, 2 * 6 ^ 2 = k * (k + 1) :=
  (nicomacheanAlpha_posIntRoot_iff (show 1 ≤ 6 by decide)).1.mp
    ⟨9, by decide, by norm_num [nicomacheanAlpha]⟩

-- For `s = 2` and `n = 3 = F_4`, a positive integral root exists.
example : ∃ h : ℕ, 0 < h ∧ nicomacheanAlpha 3 2 h = 0 :=
  (nicomacheanAlpha_posIntRoot_iff (show 1 ≤ 3 by decide)).2.1.mpr ⟨2, by decide, by decide⟩

-- For `s = 2` and `n = 3 = F_4`, every positive integral root equals `F_3 + 1 = 3`.
example (h : ℕ) (hh : 0 < h) (hroot : nicomacheanAlpha 3 2 h = 0) : h = 3 := by
  have huniq := (nicomacheanAlpha_posIntRoot_iff (show 1 ≤ 3 by decide)).2.2 2 h
    (by decide) (by decide) hh hroot
  have hfib : Nat.fib (2 * 2 - 1) = 2 := by decide
  omega

end MathlibExtTest.NumberTheory.NicomacheanTranslationsNicomacheanAlphaPosIntRootIff
