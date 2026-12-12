/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RieselRepinteger18107

namespace MetaMathlibExt

-- Compute by appending 15-bit blocks, independently of the geometric quotient.
private def appendBlocks (t : ℕ) : ℕ :=
  (List.replicate t 18107).foldl (fun acc block => acc * 32768 + block) 0

-- The least admissible length and the next length have the same odd residue.
example : appendBlocks 31 % 11184810 = 10702091 ∧ appendBlocks 87 % 11184810 = 10702091 := by
  decide +kernel

example : appendBlocks 31 % 2 = 1 := by decide +kernel

-- Check actual proper divisors for the first 24 positive exponents, using the
-- independently constructed repinteger rather than the proof's fixed residue.
example : ∀ i : Fin 24, ∃ p ∈ [3, 7, 5, 17, 13, 241],
    2 ≤ p ∧ p < appendBlocks 31 * 2 ^ ((i : ℕ) + 1) - 1 ∧
    p ∣ appendBlocks 31 * 2 ^ ((i : ℕ) + 1) - 1 := by decide +kernel

example : IsRieselNumber (repstring 2 18107 0 31) :=
  isRieselNumber_repstring_18107 (by decide)

end MetaMathlibExt
