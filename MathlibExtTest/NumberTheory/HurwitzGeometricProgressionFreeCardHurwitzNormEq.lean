/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeCardHurwitzNormEq
import Mathlib.Tactic.NormNum

/-!
# Tests for Hurwitz norm counts

Concrete positive norms cover odd numbers, an even number with an odd prime
factor, a repeated odd prime factor, and a power of two.

Source: Megumi Asada, Bruce Fang, Eva Fourakis, Sarah Manski, Nathan McNew, Steven J. Miller,
Gwyneth Moreland, Ajmain Yamin, and Sindy Xin Zhang, *Avoiding 3-Term Geometric Progressions
in Hurwitz Quaternions*, Journal of Integer Sequences 27 (2024), Article 24.7.7
(arXiv:1807.07605).
-/

namespace MathlibExtTest.NumberTheory.HurwitzGeometricProgressionFreeCardHurwitzNormEq

set_option quotPrecheck false in
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)

example :
    (Set.ofPred fun q : Quaternion ℚ => q ∈ 𝐇 ∧ Quaternion.normSq q = ((3 : ℕ) : ℚ)).ncard =
      96 := by
  rw [MetaMathlibExt.card_hurwitz_norm_eq 3 (by norm_num)]
  decide

example :
    (Set.ofPred fun q : Quaternion ℚ => q ∈ 𝐇 ∧ Quaternion.normSq q = ((6 : ℕ) : ℚ)).ncard =
      96 := by
  rw [MetaMathlibExt.card_hurwitz_norm_eq 6 (by norm_num)]
  decide

example :
    (Set.ofPred fun q : Quaternion ℚ => q ∈ 𝐇 ∧ Quaternion.normSq q = ((9 : ℕ) : ℚ)).ncard =
      312 := by
  rw [MetaMathlibExt.card_hurwitz_norm_eq 9 (by norm_num)]
  decide

example :
    (Set.ofPred fun q : Quaternion ℚ => q ∈ 𝐇 ∧ Quaternion.normSq q = ((4 : ℕ) : ℚ)).ncard =
      24 := by
  rw [MetaMathlibExt.card_hurwitz_norm_eq 4 (by norm_num)]
  decide

end MathlibExtTest.NumberTheory.HurwitzGeometricProgressionFreeCardHurwitzNormEq
