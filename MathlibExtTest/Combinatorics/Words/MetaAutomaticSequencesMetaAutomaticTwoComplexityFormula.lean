/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityFormula

/-!
# Tests for the second meta-automatic sequence complexity formula

Concrete lengths exercise all seven formula branches and their shared endpoints.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Proposition 37 (`jis-2026-26.4.1-prop-37`).
-/

namespace MathlibExtTest.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityFormula

open MetaMathlibExt

example : wordFactorComplexity metaAutomaticTwo 1 = 2 :=
  metaAutomaticTwo_complexity_formula.1

example : (wordFactorComplexity metaAutomaticTwo 64 : ℤ) = 158 := by
  have h := ((metaAutomaticTwo_complexity_formula.2 64 (by decide)).1 (by decide)).1 (by decide)
  have hlog : Nat.log 2 64 = 6 := by decide
  simpa [hlog] using h

example : (wordFactorComplexity metaAutomaticTwo 80 : ℤ) = 220 := by
  have h := ((metaAutomaticTwo_complexity_formula.2 80 (by decide)).1 (by decide)).2.1 (by decide)
  have hlog : Nat.log 2 80 = 6 := by decide
  simpa [hlog] using h

example : (wordFactorComplexity metaAutomaticTwo 120 : ℤ) = 366 := by
  have h := ((metaAutomaticTwo_complexity_formula.2 120 (by decide)).1 (by decide)).2.2 (by decide)
  have hlog : Nat.log 2 120 = 6 := by decide
  simpa [hlog] using h

example : (wordFactorComplexity metaAutomaticTwo 16 : ℤ) = 46 := by
  have h := ((metaAutomaticTwo_complexity_formula.2 16 (by decide)).2.1 (by decide)).1 (by decide)
  have hlog : Nat.log 2 16 = 4 := by decide
  simpa [hlog] using h

example : (wordFactorComplexity metaAutomaticTwo 20 : ℤ) = 60 := by
  have h := ((metaAutomaticTwo_complexity_formula.2 20 (by decide)).2.1 (by decide)).2.1 (by decide)
  have hlog : Nat.log 2 20 = 4 := by decide
  simpa [hlog] using h

example : (wordFactorComplexity metaAutomaticTwo 28 : ℤ) = 86 := by
  have h := ((metaAutomaticTwo_complexity_formula.2 28 (by decide)).2.1 (by decide)).2.2 (by decide)
  have hlog : Nat.log 2 28 = 4 := by decide
  simpa [hlog] using h

example : (wordFactorComplexity metaAutomaticTwo 6 : ℤ) = 14 := by
  have h := ((metaAutomaticTwo_complexity_formula.2 6 (by decide)).2.2 (by decide))
  have hlog : Nat.log 2 6 = 2 := by decide
  simpa [hlog] using h

example : (wordFactorComplexity metaAutomaticTwo 65 : ℤ) = 160 := by
  have h := ((metaAutomaticTwo_complexity_formula.2 65 (by decide)).1 (by decide)).2.1 (by decide)
  have hlog : Nat.log 2 65 = 6 := by decide
  simpa [hlog] using h

example : (wordFactorComplexity metaAutomaticTwo 113 : ℤ) = 352 := by
  have h := ((metaAutomaticTwo_complexity_formula.2 113 (by decide)).1 (by decide)).2.2 (by decide)
  have hlog : Nat.log 2 113 = 6 := by decide
  simpa [hlog] using h

example : (wordFactorComplexity metaAutomaticTwo 17 : ℤ) = 48 := by
  have h := ((metaAutomaticTwo_complexity_formula.2 17 (by decide)).2.1 (by decide)).2.1 (by decide)
  have hlog : Nat.log 2 17 = 4 := by decide
  simpa [hlog] using h

example : (wordFactorComplexity metaAutomaticTwo 25 : ℤ) = 80 := by
  have h := ((metaAutomaticTwo_complexity_formula.2 25 (by decide)).2.1 (by decide)).2.2 (by decide)
  have hlog : Nat.log 2 25 = 4 := by decide
  simpa [hlog] using h

example : (wordFactorComplexity metaAutomaticTwo 3 : ℤ) = 6 := by
  have h := ((metaAutomaticTwo_complexity_formula.2 3 (by decide)).2.1 (by decide)).2.1 (by decide)
  have hlog : Nat.log 2 3 = 1 := by decide
  simpa [hlog] using h

example : (wordFactorComplexity metaAutomaticTwo 4 : ℤ) = 10 := by
  have h := ((metaAutomaticTwo_complexity_formula.2 4 (by decide)).2.2 (by decide))
  have hlog : Nat.log 2 4 = 2 := by decide
  simpa [hlog] using h

end MathlibExtTest.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityFormula
