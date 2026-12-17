/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.Basic
import MathlibExt.Combinatorics.Enumerative.WordInversions

open MathlibExt MetaMathlibExt Polynomial

-- There is one empty word, even on the empty alphabet.
example : ∑ w : WordsOfContent (Fin.elim0 : Fin 0 → ℕ), (X : ℕ[X]) ^ w.val.inversionCount = 1 := by
  rw [sum_pow_inversionCount_wordsOfContent]; rfl

-- The distinct binary words 011, 101, and 110 have respectively zero, one, and two inversions.
example : ∑ w : WordsOfContent ![1, 2], (X : ℕ[X]) ^ w.val.inversionCount = 1 + X + X ^ 2 := by
  rw [sum_pow_inversionCount_binary]
  simp [gaussBinom]

-- Four letters, with the middle symbol repeated: [4; 1, 2, 1] at q = 2 is 105.
example : ∑ w : WordsOfContent ![1, 2, 1], (2 : ℕ) ^ w.val.inversionCount = 105 := by
  rw [sum_pow_inversionCount_wordsOfContent]
  decide

-- Zero multiplicities are permitted, including for the least letter.
example : ∑ w : WordsOfContent ![0, 2, 1], (2 : ℕ) ^ w.val.inversionCount = 7 := by
  rw [sum_pow_inversionCount_wordsOfContent]
  decide
