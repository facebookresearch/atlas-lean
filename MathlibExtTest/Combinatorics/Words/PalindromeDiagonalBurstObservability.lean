/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.PalindromeDiagonalBurstObservability
public meta import MathlibExt.Combinatorics.Words.PalindromeDiagonalBurstObservability

import Mathlib.Tactic
open MirrorBurst Polynomial
-- For every four-bit word, erasing two adjacent diagonals is safe; erasing these three is not.
example (p : Polynomial ℤ) (w : word 3 p) :
    (¬∃ q : Polynomial ℤ,word 3 q ∧ q≠p ∧ q≠ -p ∧
      ∀ i,i < 2 ∨ 3 < i → (q^2).coeff i=(p^2).coeff i) ∧
      ∃ q : Polynomial ℤ,word 3 q ∧ q≠p ∧ q≠ -p ∧
        ∀ i,i < 2 ∨ 4 < i → (q^2).coeff i=(p^2).coeff i := by
  rw [burst _ _ _ _ w,burst _ _ _ _ w]; exact ⟨by omega,2,by decide⟩
