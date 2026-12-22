/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ContinuedFractions.DenominatorCap
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Tactic.Linarith

/-! # Examples of denominator-capped nearest rationals -/

-- At the exact cap there is no need to take a successor of the last convergent.
example : ∃ y : ℚ, y = -3 / 7 ∧ ∀ v : ℚ, v.den ≤ 7 → |(-3 / 7) - y| ≤ |(-3 / 7) - v| := by
  obtain ⟨y, _, hy, h⟩ := Rat.exists_nearest_of_denominator_cap (-3 / 7) (Q := 7)
    (by decide +kernel)
  exact ⟨y, by simpa only [show ((-3 / 7 : ℚ)).den ≤ 7 by decide +kernel, ↓reduceIte] using h, hy⟩

-- For 3/7 at cap 5 the last admissible convergent 1/2 loses to the intermediate fraction 2/5.
example (v : ℚ) (hv : v.den ≤ 5) : |(3 / 7 : ℚ) - 2 / 5| ≤ |3 / 7 - v| := by
  let g := GenContFract.of (3 / 7 : ℚ)
  obtain ⟨y, _, hbest, h⟩ := Rat.exists_nearest_of_denominator_cap (3 / 7) (Q := 5)
    (by decide +kernel)
  simp only [show ¬(3 / 7 : ℚ).den ≤ 5 by decide +kernel, ↓reduceIte] at h
  obtain ⟨n, t, hlo, hhi, ht, ht', hwhich⟩ := h
  change g.dens n ≤ 5 at hlo
  change 5 < g.dens (n + 1) at hhi
  have hmono : Monotone g.dens := monotone_nat_of_le_succ fun _ => GenContFract.of_den_mono
  have hn : n = 1 := by
    have h₁ : g.dens 1 = 2 := by decide +kernel
    have h₂ : g.dens 2 = 7 := by decide +kernel
    by_contra! h
    rcases Nat.eq_zero_or_pos n with h₀ | hn
    · subst n; linarith
    · have := hmono (show 2 ≤ n by omega)
      linarith
  subst n
  change (t : ℚ) * (g.contsAux 2).b + (g.contsAux 1).b ≤ 5 at ht
  change (5 : ℚ) < (t + 1 : ℚ) * (g.contsAux 2).b + (g.contsAux 1).b at ht'
  have h₂ : (g.contsAux 2).b = 2 := by decide +kernel
  have h₁ : (g.contsAux 1).b = 1 := by decide +kernel
  rw [h₁, h₂] at ht ht'
  have ht₂ : t = 2 := by
    have h₃ : (t : ℚ) ≤ 2 := by linarith
    have h₄ : (1 : ℚ) < t := by linarith
    have : t ≤ 2 := by exact_mod_cast h₃
    have : 1 < t := by exact_mod_cast h₄
    omega
  subst t
  change y = g.convs 1 ∨ y = (2 * (g.contsAux 2).a + (g.contsAux 1).a) /
    (2 * (g.contsAux 2).b + (g.contsAux 1).b) at hwhich
  rcases hwhich with h | h
  · have hbad := hbest (2 / 5) (by decide +kernel)
    rw [h, show g.convs 1 = 1 / 2 by decide +kernel] at hbad
    norm_num at hbad
  · have hy : y = 2 / 5 := h.trans (by decide +kernel)
    simpa only [hy] using hbest v hv

-- The initial sentinel gives 1/1 as the other endpoint in the tie at x = 1/2, Q = 1.
example :
    let g := GenContFract.of (1 / 2 : ℚ)
    let C := g.contsAux 1
    let P := g.contsAux 0
    g.dens 0 = 1 ∧ 1 < g.dens 1 ∧ C.b + P.b = 1 ∧ 1 < 2 * C.b + P.b ∧
      |(1 / 2 : ℚ) - g.convs 0| = |(1 / 2 : ℚ) - (C.a + P.a) / (C.b + P.b)| := by
  decide +kernel

-- At cap 2 for 3/7 even one current denominator is too much to add to the preceding one.
example :
    let g := GenContFract.of (3 / 7 : ℚ)
    let C := g.contsAux 2
    let P := g.contsAux 1
    C.b = 2 ∧ 2 < g.dens 2 ∧ P.b ≤ 2 ∧ 2 < C.b + P.b := by
  decide +kernel
