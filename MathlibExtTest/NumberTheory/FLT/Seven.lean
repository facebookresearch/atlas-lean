/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FLT.Seven

/-! # Tests for Fermat's Last Theorem at exponent seven -/

-- The triple `(3, 4, 5)` is a solution at exponent two, but not at seven.
example : (3 : ℕ) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧ (3 : ℕ) ^ 7 + 4 ^ 7 ≠ 5 ^ 7 := by decide

-- Nonzero inputs matter at exponent seven.
example : (0 : ℕ) ^ 7 + 1 ^ 7 = 1 ^ 7 := by decide

example (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 7 + b ^ 7 ≠ c ^ 7 :=
  MetaMathlibExt.fermatLastTheoremSeven a b c ha hb hc

-- Mathlib's equivalence also gives the version for signed nonzero integers.
example (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 7 + b ^ 7 ≠ c ^ 7 :=
  fermatLastTheoremFor_iff_int.mp MetaMathlibExt.fermatLastTheoremSeven a b c ha hb hc
