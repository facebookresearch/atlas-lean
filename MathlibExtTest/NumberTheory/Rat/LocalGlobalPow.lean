/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Rat.LocalGlobalPow

/-! # Tests for `MathlibExt.NumberTheory.Rat.LocalGlobalPow` -/

namespace MathlibExtTest.RatLocalGlobalPow

open Rat

-- A rational number that is an `n`-th power in `ℝ` and in every `ℚ_[p]` is one in `ℚ`.
example (n : ℕ) (r : ℚ) (hreal : ∃ x : ℝ, x ^ n = r)
    (hpadic : ∀ (p : ℕ) [Fact p.Prime], ∃ x : ℚ_[p], x ^ n = r) : ∃ s : ℚ, s ^ n = r :=
  exists_pow_eq_of_exists_pow_eq_real_of_forall_padic hreal hpadic

-- The case `n = 2` recovers the square case in the form `∃ s, s ^ 2 = r`.
example (r : ℚ) (hreal : IsSquare (r : ℝ))
    (hpadic : ∀ (p : ℕ) [Fact p.Prime], IsSquare (r : ℚ_[p])) : ∃ s : ℚ, s ^ 2 = r := by
  refine exists_pow_eq_of_exists_pow_eq_real_of_forall_padic ?_ fun p _ => ?_
  · obtain ⟨x, hx⟩ := hreal
    exact ⟨x, by rw [hx, sq]⟩
  · obtain ⟨x, hx⟩ := hpadic p
    exact ⟨x, by rw [hx, sq]⟩

-- Contrapositive form: a rational number that is not an `n`-th power fails to be one at some
-- place.
example (n : ℕ) (r : ℚ) (hr : ¬∃ s : ℚ, s ^ n = r) :
    (¬∃ x : ℝ, x ^ n = r) ∨ ∃ (p : ℕ) (_ : Fact p.Prime), ¬∃ x : ℚ_[p], x ^ n = r := by
  by_contra h
  refine hr (exists_pow_eq_iff_exists_pow_eq_real_and_forall_padic.2 ⟨?_, fun p hp => ?_⟩)
  · exact not_not.1 fun h' => h (Or.inl h')
  · exact not_not.1 fun h' => h (Or.inr ⟨p, hp, h'⟩)

-- The easy direction: `-8 = (-2) ^ 3` is a cube in `ℝ` and in every `ℚ_[p]`.
example : (∃ x : ℝ, x ^ 3 = ((-8 : ℚ) : ℝ)) ∧
    ∀ (p : ℕ) [Fact p.Prime], ∃ x : ℚ_[p], x ^ 3 = ((-8 : ℚ) : ℚ_[p]) :=
  exists_pow_eq_iff_exists_pow_eq_real_and_forall_padic.1 ⟨-2, by norm_num⟩

-- With `n = 0`, only `r = 1` is a `0`-th power.
example (r : ℚ) (h : ∃ s : ℚ, s ^ 0 = r) : r = 1 := by
  obtain ⟨s, hs⟩ := h
  rw [← hs, pow_zero]

end MathlibExtTest.RatLocalGlobalPow
