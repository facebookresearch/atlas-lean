/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.RamificationInertia.HerbrandPhi

/-!
# Tests for the Herbrand function `φ`

The formula (1.40) of Fontaine–Ouyang on `[0, 1]`, the value at `1`, monotonicity and the
derivative at `1 / 2`.
-/

open Ideal

variable {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B] [Finite G] (P : Ideal B)

/-- On `[0, 1]`, `φ(u) = u g_1 / g_0`. -/
example {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    herbrandFunction G P u =
      u * Nat.card (ramificationGroup G P 1) / Nat.card (ramificationGroup G P 0) := by
  have := herbrandFunction_eq G P 0 (u := u) (by simpa using h0) (by simpa using h1)
  simpa using this

/-- `φ(1) + 1 = (g_0 + g_1) / g_0`. -/
example :
    herbrandFunction G P 1 + 1 =
      ((Nat.card (ramificationGroup G P 0) : ℝ) + Nat.card (ramificationGroup G P 1)) /
        Nat.card (ramificationGroup G P 0) := by
  have := herbrandFunction_natCast_add_one G P 1
  simpa [Finset.sum_range_succ] using this

/-- `φ(u) > -1` for `u > -1`. -/
example {u : ℝ} (hu : -1 < u) : -1 < herbrandFunction G P u := by
  have := strictMono_herbrandFunction G P hu
  rwa [herbrandFunction_neg_one] at this

/-- At `1 / 2` the derivative of `φ` is `1 / (G_0 : G_1)`. -/
example :
    HasDerivAt (herbrandFunction G P)
      ((ramificationGroup G P 1).relIndex (ramificationGroup G P 0) : ℝ)⁻¹ (1 / 2) := by
  have h : ∀ n : ℤ, (1 / 2 : ℝ) ≠ n := by
    intro n hn
    have h1 : (0 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have h3 : (0 : ℤ) < n := by exact_mod_cast h1
    have h4 : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hc : ⌈(1 / 2 : ℝ)⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have := hasDerivAt_herbrandFunction G P h
  rwa [herbrandDensity, hc] at this
