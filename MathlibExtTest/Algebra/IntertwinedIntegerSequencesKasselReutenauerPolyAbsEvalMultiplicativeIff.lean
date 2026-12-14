/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntertwinedIntegerSequencesKasselReutenauerPolyAbsEvalMultiplicativeIff
import Mathlib.Tactic.NormNum

/-!
# Tests for absolute multiplicativity of Kassel–Reutenauer evaluations

These examples exercise the four allowed integers, exclude `1` and `3`, and check a failure
of multiplicativity for indices with a common factor.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Proposition 2.5
(arXiv:2507.15780).
-/

open Polynomial MetaMathlibExt

namespace MathlibExtTest.Algebra.IntertwinedIntegerSequencesKasselReutenauerPolyAbsEvalMultiplicativeIff

example : |(kasselReutenauerPoly 10).eval (-2 : ℤ)| =
    |(kasselReutenauerPoly 2).eval (-2 : ℤ)| * |(kasselReutenauerPoly 5).eval (-2 : ℤ)| := by
  exact (kasselReutenauerPoly_abs_eval_multiplicative_iff (-2)).mpr (by decide)
    2 5 (by decide) (by decide) (by decide)

example : |(kasselReutenauerPoly 21).eval (-1 : ℤ)| =
    |(kasselReutenauerPoly 3).eval (-1 : ℤ)| * |(kasselReutenauerPoly 7).eval (-1 : ℤ)| := by
  exact (kasselReutenauerPoly_abs_eval_multiplicative_iff (-1)).mpr (by decide)
    3 7 (by decide) (by decide) (by decide)

example : |(kasselReutenauerPoly 33).eval (0 : ℤ)| =
    |(kasselReutenauerPoly 3).eval (0 : ℤ)| * |(kasselReutenauerPoly 11).eval (0 : ℤ)| := by
  exact (kasselReutenauerPoly_abs_eval_multiplicative_iff (0)).mpr (by decide)
    3 11 (by decide) (by decide) (by decide)

example : |(kasselReutenauerPoly 6).eval (2 : ℤ)| =
    |(kasselReutenauerPoly 2).eval (2 : ℤ)| * |(kasselReutenauerPoly 3).eval (2 : ℤ)| := by
  exact (kasselReutenauerPoly_abs_eval_multiplicative_iff (2)).mpr (by decide)
    2 3 (by decide) (by decide) (by decide)

example : ¬ (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m.Coprime n →
    |(kasselReutenauerPoly (m * n)).eval (1 : ℤ)| =
      |(kasselReutenauerPoly m).eval (1 : ℤ)| * |(kasselReutenauerPoly n).eval (1 : ℤ)|) := by
  rw [kasselReutenauerPoly_abs_eval_multiplicative_iff]
  decide

example : ¬ (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m.Coprime n →
    |(kasselReutenauerPoly (m * n)).eval (3 : ℤ)| =
      |(kasselReutenauerPoly m).eval (3 : ℤ)| * |(kasselReutenauerPoly n).eval (3 : ℤ)|) := by
  rw [kasselReutenauerPoly_abs_eval_multiplicative_iff]
  decide

example : |(kasselReutenauerPoly 4).eval (2 : ℤ)| ≠
    |(kasselReutenauerPoly 2).eval (2 : ℤ)| * |(kasselReutenauerPoly 2).eval (2 : ℤ)| := by
  have h2 := (kasselReutenauerPoly_eq_chebyshevCPartialSum_iff 2 (by decide)).mpr
    ⟨1, by decide⟩
  have h4 := (kasselReutenauerPoly_eq_chebyshevCPartialSum_iff 4 (by decide)).mpr
    ⟨2, by decide⟩
  rw [h2, h4]
  norm_num only
  rw [chebyshevCPartialSum_recurrence 2 (by decide)]
  norm_num [chebyshevCPartialSum_one_two.1, chebyshevCPartialSum_one_two.2]

end MathlibExtTest.Algebra.IntertwinedIntegerSequencesKasselReutenauerPolyAbsEvalMultiplicativeIff
