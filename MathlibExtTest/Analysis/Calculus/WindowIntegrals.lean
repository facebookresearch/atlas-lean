/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.WindowIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

open Function Finset Set MeasureTheory MathlibExt.WindowIntegrals

namespace WindowIntegralsTest

-- The two half-turn samples of 2 + cos have constant sum four, giving a periodic input.
example : ∃ f : ℝ → ℝ, Continuous f ∧ Periodic f (2*Real.pi) ∧
    ∀ x, (∫ t in x..x+Real.pi, f t) = 2 + Real.cos x := by
  apply (periodic_range_iff (q := 2) (by decide) Real.pi_ne_zero _).mpr
  refine ⟨contDiff_const.add Real.contDiff_cos, 4, fun x ↦ ?_⟩
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, zero_mul, add_zero,
    Nat.cast_one, one_mul, Real.cos_add_pi]; ring

-- C¹ regularity and the right period alone are insufficient: now the width is a full turn.
example : ¬ ∃ f : ℝ → ℝ, Continuous f ∧ Periodic f (2*(2*Real.pi)) ∧
    ∀ x, (∫ t in x..x+2*Real.pi, f t) = Real.cos x := by
  rintro H
  obtain ⟨c, hc⟩ := ((periodic_range_iff (q := 2) (by decide)
    (show 2*Real.pi ≠ 0 by positivity) _).mp H).2
  have h0 := hc 0; have hp := hc Real.pi
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, zero_mul, add_zero,
    Nat.cast_one, one_mul, Real.cos_add_two_pi, Real.cos_two_pi, Real.cos_zero,
    Real.cos_pi] at h0 hp
  linarith

-- With one backwards window per period, the only possible outputs are constants.
example (g : ℝ → ℝ × ℝ) : (∃ f : ℝ → ℝ × ℝ, Continuous f ∧ Periodic f (-1) ∧
    ∀ x, (∫ t in x..x + (-1), f t) = g x) ↔ ∃ c, ∀ x, g x = c := by
  have H := periodic_range_iff (q := 1) (by decide) (show (-1 : ℝ) ≠ 0 by norm_num) g
  simp only [Nat.cast_one, one_mul, sum_range_one, Nat.cast_zero, zero_mul, add_zero] at H
  rw [H]; refine ⟨And.right, fun ⟨c, hc⟩ ↦ ⟨?_, c, hc⟩⟩
  rw [show g = fun _ ↦ c from funext hc]; exact contDiff_const

-- A prescribed pair works precisely for an irrational ratio, including the zero-width cases
-- under Lean's convention a/0 = 0.
example (a b : ℝ) : (∀ f g : ℝ → ℝ, Continuous f → Continuous g →
    (∀ h ∈ ({a,b} : Set ℝ), ∀ x, (∫ t in x..x+h, f t) = ∫ t in x..x+h, g t) → f = g) ↔
    Irrational (a/b) := (determining_widths_iff _).trans dense_addSubgroupClosure_pair_iff

-- No pair of rational widths works, but all rational widths together do.
example (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (obs : ∀ q : ℚ, ∀ x, (∫ t in x..x+(q:ℝ), f t) = ∫ t in x..x+(q:ℝ), g t) : f = g := by
  let W := Set.range ((↑) : ℚ → ℝ)
  have denseW : Dense W := Rat.denseRange_cast
  apply (determining_widths_iff W).mpr (denseW.mono AddSubgroup.subset_closure) f g hf hg
  rintro _ ⟨q, rfl⟩; exact obs q

-- One extra period is not necessarily an ambiguity: zero integral of the difference over
-- a window is essential, and a nonzero constant never satisfies it at a nonzero width.
example {h : ℝ} (hh : h ≠ 0) : Periodic (fun _ : ℝ ↦ (1 : ℝ)) h ∧
    ¬ (∀ x : ℝ, (∫ _t in x..x+h, (1 : ℝ)) = ∫ _t in x..x+h, (0 : ℝ)) := by
  refine ⟨fun _ ↦ rfl, fun H ↦ ?_⟩
  have zero := ((same_windows_iff continuous_const continuous_const h).mp H).2
  simp [hh] at zero

-- Illustrate Lebl, Basic Analysis II, v6.3, §11.1, Exercise 11.1.9, p. 143. The complex
-- signal never vanishes but every length-one window integral is zero, including [0,1].
example : ∃ f : ℝ → ℂ, Continuous f ∧ (∀ t, f t ≠ 0) ∧
    (∫ t in 0..1, f t) = 0 ∧ ∀ x, (∫ t in x..x+1, f t) = 0 := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let f (t : ℝ) := Complex.exp (c * t)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
    Real.pi_ne_zero)) Complex.I_ne_zero
  have cyc : Periodic f 1 := by
    intro x; simp only [f, Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one,
      Complex.exp_add, c, Complex.exp_two_pi_mul_I, mul_one]
  have base : (∫ t in 0..1, f t) = 0 := by
    dsimp only [f]; rw [integral_exp_mul_complex hc]; simp [c, Complex.exp_two_pi_mul_I]
  refine ⟨f, by dsimp [f]; fun_prop, fun t ↦ Complex.exp_ne_zero _, base, fun x ↦ ?_⟩
  simpa [base] using cyc.intervalIntegral_add_eq x 0

end WindowIntegralsTest
