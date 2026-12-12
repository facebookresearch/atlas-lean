/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.ArithmeticProgressionIrreducibleArithProgPolyFloorLamPowEq
import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryRoot

/-!
# Tests for the exact floor at a power of the auxiliary root

Genuine positive roots exercise interior and endpoint exponents with non-coprime coefficients,
the weak cutoff, and the family `m = 2 * a`, `d = 1` outside that cutoff.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Proposition 5.
-/

namespace MathlibExtTest.Algebra.Polynomial.ArithmeticProgressionIrreducibleArithProgPolyFloorLamPowEq

open MetaMathlibExt

example : ∃ lam : ℝ, 0 < lam ∧
    20 * lam ^ 7 + 18 * lam ^ 6 - 32 * lam - 30 = 0 ∧
    ⌊20 * lam⌋ = 21 ∧ ⌊20 * lam ^ 2⌋ = 23 ∧ ⌊20 * lam ^ 4⌋ = 27 := by
  obtain ⟨lam, ⟨hlam, hG⟩, _⟩ :=
    (arithProgPoly_eq3_existsUnique_pos (m := 5) (a := 20) (d := 2)
      (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨lam, hlam, by convert hG using 1; norm_num, ?_, ?_, ?_⟩
  · simpa using arithProgPoly_floor_lam_pow_eq (by norm_num : 2 ≤ 5)
      (by norm_num : 0 < 20) (by norm_num : 0 < 2) 1
      (by norm_num) (by norm_num) (by norm_num) lam hlam hG
  · simpa using arithProgPoly_floor_lam_pow_eq (by norm_num : 2 ≤ 5)
      (by norm_num : 0 < 20) (by norm_num : 0 < 2) 2
      (by norm_num) (by norm_num) (by norm_num) lam hlam hG
  · simpa using arithProgPoly_floor_lam_pow_eq (by norm_num : 2 ≤ 5)
      (by norm_num : 0 < 20) (by norm_num : 0 < 2) 4
      (by norm_num) (by norm_num) (by norm_num) lam hlam hG

example : ∃ lam : ℝ, 0 < lam ∧
    2 * lam ^ 5 + lam ^ 4 - 6 * lam - 5 = 0 ∧
    ⌊2 * lam⌋ = 2 ∧ ⌊2 * lam ^ 2⌋ = 3 := by
  obtain ⟨lam, ⟨hlam, hG⟩, _⟩ :=
    (arithProgPoly_eq3_existsUnique_pos (m := 3) (a := 2) (d := 1)
      (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨lam, hlam, by convert hG using 1; norm_num, ?_, ?_⟩
  · simpa using arithProgPoly_floor_lam_pow_eq (by norm_num : 2 ≤ 3)
      (by norm_num : 0 < 2) (by norm_num : 0 < 1) 1
      (by norm_num) (by norm_num) (by norm_num) lam hlam hG
  · simpa using arithProgPoly_floor_lam_pow_eq (by norm_num : 2 ≤ 3)
      (by norm_num : 0 < 2) (by norm_num : 0 < 1) 2
      (by norm_num) (by norm_num) (by norm_num) lam hlam hG

example : ∃ lam : ℝ, 0 < lam ∧
    3 * lam ^ 8 + 2 * lam ^ 7 - 10 * lam - 9 = 0 ∧
    ⌊3 * lam⌋ = 3 ∧ ⌊3 * lam ^ 5⌋ = 7 := by
  obtain ⟨lam, ⟨hlam, hG⟩, _⟩ :=
    (arithProgPoly_eq3_existsUnique_pos (m := 6) (a := 3) (d := 1)
      (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨lam, hlam, by convert hG using 1; norm_num, ?_, ?_⟩
  · simpa using arithProgPoly_floor_lam_pow_eq (by norm_num : 2 ≤ 6)
      (by norm_num : 0 < 3) (by norm_num : 0 < 1) 1
      (by norm_num) (by norm_num) (by norm_num) lam hlam hG
  · simpa using arithProgPoly_floor_lam_pow_eq (by norm_num : 2 ≤ 6)
      (by norm_num : 0 < 3) (by norm_num : 0 < 1) 5
      (by norm_num) (by norm_num) (by norm_num) lam hlam hG

example : ∃ lam : ℝ, 0 < lam ∧ lam ^ 4 - 4 * lam - 3 = 0 ∧ ⌊lam⌋ = 1 := by
  obtain ⟨lam, ⟨hlam, hG⟩, _⟩ :=
    (arithProgPoly_eq3_existsUnique_pos (m := 2) (a := 1) (d := 1)
      (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨lam, hlam, by convert hG using 1; norm_num, ?_⟩
  simpa using arithProgPoly_floor_lam_pow_eq (by norm_num : 2 ≤ 2)
    (by norm_num : 0 < 1) (by norm_num : 0 < 1) 1
    (by norm_num) (by norm_num) (by norm_num) lam hlam hG

example : ∃ lam : ℝ, 0 < lam ∧
    3 * lam ^ 4 + lam ^ 3 - 9 * lam - 7 = 0 ∧ ⌊3 * lam⌋ = 4 := by
  obtain ⟨lam, ⟨hlam, hG⟩, _⟩ :=
    (arithProgPoly_eq3_existsUnique_pos (m := 2) (a := 3) (d := 2)
      (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨lam, hlam, by convert hG using 1; norm_num, ?_⟩
  simpa using arithProgPoly_floor_lam_pow_eq (by norm_num : 2 ≤ 2)
    (by norm_num : 0 < 3) (by norm_num : 0 < 2) 1
    (by norm_num) (by norm_num) (by norm_num) lam hlam hG

example : ∃ lam : ℝ, 0 < lam ∧
    5 * lam ^ 4 + 2 * lam ^ 3 - 14 * lam - 11 = 0 ∧ ⌊5 * lam⌋ = 7 := by
  obtain ⟨lam, ⟨hlam, hG⟩, _⟩ :=
    (arithProgPoly_eq3_existsUnique_pos (m := 2) (a := 5) (d := 3)
      (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨lam, hlam, by convert hG using 1; norm_num, ?_⟩
  simpa using arithProgPoly_floor_lam_pow_eq (by norm_num : 2 ≤ 2)
    (by norm_num : 0 < 5) (by norm_num : 0 < 3) 1
    (by norm_num) (by norm_num) (by norm_num) lam hlam hG

end MathlibExtTest.Algebra.Polynomial.ArithmeticProgressionIrreducibleArithProgPolyFloorLamPowEq
