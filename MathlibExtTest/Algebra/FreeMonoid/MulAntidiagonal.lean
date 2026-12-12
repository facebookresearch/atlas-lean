/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Tests for factorizations of a word
-/
module

import MathlibExt.Algebra.FreeMonoid.MulAntidiagonal

/-!
# Tests for factorizations of a word

The factorizations of concrete words: their number, a factorization that occurs, a swapped
pair that does not, and the single factorization of the empty word.
-/

namespace FreeMonoid.MulAntidiagonalTest

open FreeMonoid

example : (Finset.mulAntidiagonal (ofList [1, 2, 3] : FreeMonoid ℕ)).card = 4 := by
  rw [card_mulAntidiagonal]
  rfl

example : ((ofList [1], ofList [2]) : FreeMonoid ℕ × FreeMonoid ℕ) ∈
    Finset.mulAntidiagonal (ofList [1, 2]) := by
  decide

example : ((ofList [2], ofList [1]) : FreeMonoid ℕ × FreeMonoid ℕ) ∉
    Finset.mulAntidiagonal (ofList [1, 2]) := by
  decide

/-- The empty word has the single factorization `ε = ε ε`. -/
example : Finset.mulAntidiagonal (1 : FreeMonoid ℕ) = {(1, 1)} := by
  decide

example : (Finset.mulAntidiagonal (ofList [1, 2] : FreeMonoid ℕ)) =
    {(1, ofList [1, 2]), (ofList [1], ofList [2]), (ofList [1, 2], 1)} := by
  decide

end FreeMonoid.MulAntidiagonalTest
