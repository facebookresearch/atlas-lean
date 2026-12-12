/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeSSupUpperDensityHurwitzGpFreeBounds
import Mathlib.Tactic.NormNum

/-!
# Strict numerical bounds for the Hurwitz density supremum

The two bounds place the supremum strictly between 94 percent and 96 percent.

Source: Megumi Asada, Bruce Fang, Eva Fourakis, Sarah Manski, Nathan McNew, Steven J. Miller,
Gwyneth Moreland, Ajmain Yamin, and Sindy Xin Zhang, *Avoiding 3-Term Geometric Progressions
in Hurwitz Quaternions*, Journal of Integer Sequences 27 (2024), Article 24.7.7
(arXiv:1807.07605).
-/

namespace MathlibExtTest.NumberTheory
namespace HurwitzGeometricProgressionFreeSSupUpperDensityHurwitzGpFreeBounds

set_option quotPrecheck false in
/-- The Hurwitz order: quaternions with all coordinates in `ℤ` or all in `ℤ + 1/2`. -/
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)
set_option quotPrecheck false in
/-- `S(N)`: nonzero Hurwitz quaternions of norm at most `N`. -/
local notation "𝐒" N:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ q ≠ 0 ∧ Quaternion.normSq q ≤ ((N : ℕ) : ℚ)
set_option quotPrecheck false in
/-- The density ratio `|A ∩ S(N)| / |S(N)|`. -/
local notation "ρ" A:max N:max =>
  ((Set.ncard (A ∩ 𝐒 N) : ℝ) / (Set.ncard (𝐒 N) : ℝ))
set_option quotPrecheck false in
/-- `A ⊆ Q_Hur` contains no triple `(a, ar, ar²)` with `a, r ≠ 0` and `r` a non-unit. -/
local notation "GPFree" A:max => A ⊆ 𝐇 ∧ ∀ a ∈ 𝐇, ∀ r ∈ 𝐇, a ≠ 0 → r ≠ 0 →
  Quaternion.normSq r ≠ 1 → ¬ (a ∈ A ∧ a * r ∈ A ∧ a * r ^ 2 ∈ A)
set_option quotPrecheck false in
local notation "mHur" => sSup (Set.ofPred fun x : ℝ => ∃ A : Set (Quaternion ℚ), GPFree A ∧
  Filter.limsup (fun N : ℕ => ρ A N) Filter.atTop = x)

example : (94 / 100 : ℝ) < mHur := by
  have h := MetaMathlibExt.sSup_upperDensity_hurwitz_gpFree_bounds
  exact (by norm_num : (94 / 100 : ℝ) < 17665627 / 18662400).trans_le h.1

example : mHur < (96 / 100 : ℝ) := by
  have h := MetaMathlibExt.sSup_upperDensity_hurwitz_gpFree_bounds
  exact h.2.trans_lt (by norm_num : (20 / 21 : ℝ) < 96 / 100)

end HurwitzGeometricProgressionFreeSSupUpperDensityHurwitzGpFreeBounds
end MathlibExtTest.NumberTheory
