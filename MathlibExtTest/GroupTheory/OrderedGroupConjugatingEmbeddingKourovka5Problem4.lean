/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
import MathlibExt.GroupTheory.OrderedGroupThreeClassesEmbeddingKourovka11Problem68

open MathlibExt.GroupTheory.OrderedGroupConjugatingEmbeddingKourovka5Problem4Wanted

example : ¬ positiveElementsConjugateInExtension := positiveElementsConjugateInExtension_refuted

private abbrev t : Multiplicative ℤ := Multiplicative.ofAdd 1

-- In the infinite cyclic group itself, compute the two signs and test the root obstruction.
example : 1 < t ^ 2 ∧ 1 < t := by
  rw [pow_two]
  change (0 : ℤ) < 1 + 1 ∧ (0 : ℤ) < 1
  decide

example (s : Multiplicative ℤ) : s ^ 2 ≠ t := by
  rw [pow_two]
  change s.toAdd + s.toAdd ≠ (1 : ℤ)
  omega

-- Conjugating the square in the infinite cyclic group gives 2, not 1, in additive coordinates.
example : ¬ IsConj (t ^ 2) t := by
  rw [isConj_iff, pow_two]
  rintro ⟨s, hs⟩
  change s.toAdd + (1 + 1) + -s.toAdd = (1 : ℤ) at hs
  omega
