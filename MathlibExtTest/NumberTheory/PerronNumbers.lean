/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PerronNumbers

open MetaMathlibExt Polynomial

/-- Use the canonical Pisot predicate at the first natural number in the class. -/
private theorem two_isPisot : IsPisotNumber (2 : ℝ) :=
  (isPisotNumber_natCast_iff 2).2 (by decide)

example : IsPerronNumber (2 : ℝ) :=
  two_isPisot.isPerronNumber

example : ¬ IsPisotNumber (1 : ℝ) := by
  intro h
  have hcast : IsPisotNumber ((1 : ℕ) : ℝ) := by simpa only [Nat.cast_one] using h
  exact (by decide : ¬ 2 ≤ 1) ((isPisotNumber_natCast_iff 1).mp hcast)

example {z : ℂ} (hz : aeval z (minpoly ℤ (2 : ℝ)) = 0) (hne : z ≠ (2 : ℂ)) :
    ‖z‖ < 1 :=
  ((isPisotNumber_iff (2 : ℝ)).mp two_isPisot).2.2 z hz hne

example : ¬ IsSalemNumber (2 : ℝ) :=
  two_isPisot.not_isSalemNumber

example : ¬ IsAntiPisotNumber (2 : ℝ) :=
  two_isPisot.not_isAntiPisotNumber

example {x : ℝ} (hx : IsSalemNumber x) : IsPerronNumber x ∧ ¬ IsAntiPisotNumber x :=
  ⟨hx.isPerronNumber, hx.not_isAntiPisotNumber⟩

example {x : ℝ} (hx : IsSalemNumber x) :
    aeval ((x : ℂ)⁻¹) (minpoly ℤ x) = 0 ∧ 4 ≤ (minpoly ℤ x).natDegree := by
  obtain ⟨_, _, _, hdeg, hinv, _⟩ := (isSalemNumber_iff x).mp hx
  exact ⟨hinv, hdeg⟩

example {x : ℝ} (hi : IsIntegral ℤ x) (hx : 1 < x) (heven : Even (minpoly ℤ x).natDegree)
    (hdeg : 4 ≤ (minpoly ℤ x).natDegree) (hinv : aeval ((x : ℂ)⁻¹) (minpoly ℤ x) = 0)
    (hcircle : ∀ z : ℂ, aeval z (minpoly ℤ x) = 0 →
      z ≠ (x : ℂ) → z ≠ (x : ℂ)⁻¹ → ‖z‖ = 1) :
    IsSalemNumber x :=
  (isSalemNumber_iff x).mpr ⟨hi, hx, heven, hdeg, hinv, hcircle⟩

example : IsStrictlyPerronPolynomial (X ^ 3 - C (1 : ℤ) * X ^ 2 - C 3) :=
  trinomial_strictlyPerron 3 1 3 (by decide) (by decide) Nat.prime_three (by decide)

example :
    ∃ x : ℝ, minpoly ℤ x = X ^ 2 - C (1 : ℤ) * X ^ 1 - C 3 ∧
      IsPerronNumber x ∧ ¬ IsPisotNumber x ∧ ¬ IsAntiPisotNumber x ∧ ¬ IsSalemNumber x :=
  (trinomial_strictlyPerron 2 1 3 (by decide) (by decide) Nat.prime_three (by decide)).2
