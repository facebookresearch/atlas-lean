/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.PrescribedMovingMoments
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.NormNum

open Set Filter MathlibExt.MomentRealization
open scoped Topology ContDiff Polynomial

-- In the middle third a smooth density can have mass zero but first moment one.
example : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Ioo (1/3 : ℝ) (2/3) ∧
    (∫ x in (0 : ℝ)..1, f x) = 0 ∧ (∫ x in (0 : ℝ)..1, x * f x) = 1 := by
  obtain ⟨f, hf, hs, hm⟩ := exists_smooth_prescribed_moments (a := 1/3) (b := 2/3) (by norm_num)
    (by norm_num) (by norm_num) 2 (fun k ↦ (k : ℝ))
  exact ⟨f, hf, hs, by simpa using hm 0 (by decide), by simpa using hm 1 (by decide)⟩

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.12(a), p. 244: the integrals
-- increase to infinity while the functions tend to zero pointwise. Here the nth integral is n.
example : ∃ f : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧
    (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧
    StrictMono (fun n ↦ ∫ x in (0 : ℝ)..1, f n x) ∧
    Tendsto (fun n ↦ ∫ x in (0 : ℝ)..1, f n x) atTop atTop := by
  obtain ⟨f, hf, _, hz, hm⟩ := exists_eventually_vanishing_prescribed_moments (fun _ ↦ 1)
    (fun n _ ↦ (n : ℝ))
  have mass (n : ℕ) : (∫ x in (0 : ℝ)..1, f n x) = n := by simpa using hm n 0 (by decide)
  refine ⟨f, hf, fun x ↦ tendsto_const_nhds.congr' ((hz x).mono fun n h ↦ h.self_of_nhds.symm),
    ?_, ?_⟩
  · intro n m h; simpa only [mass] using (Nat.cast_lt.mpr h : (n : ℝ) < m)
  · simpa only [mass] using (tendsto_natCast_atTop_atTop (R := ℝ))

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.12(b), p. 244: alternating integrals
-- beginning at minus one, while every point eventually sees only zero function values.
example : ∃ f : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧ (∀ x, ∀ᶠ n in atTop, f n x = 0) ∧
    ∀ n, (∫ x in (0 : ℝ)..1, f n x) = (-1 : ℝ) ^ (n+1) := by
  obtain ⟨f, hf, _, hz, hm⟩ := exists_eventually_vanishing_prescribed_moments (fun _ ↦ 1)
    (fun n _ ↦ (-1 : ℝ) ^ (n+1))
  exact ⟨f, hf, fun x ↦ (hz x).mono fun n h ↦ h.self_of_nhds,
    fun n ↦ by simpa using hm n 0 (by decide)⟩

-- Although each function is supported near zero, integration against it eventually evaluates
-- every fixed polynomial at 2, outside the integration interval.
example : ∃ f : ℕ → ℝ → ℝ, (∀ n, tsupport (f n) ⊆ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))) ∧
    ∀ p : ℝ[X], ∀ᶠ n in atTop, (∫ x in (0 : ℝ)..1, p.eval x * f n x) = p.eval 2 := by
  obtain ⟨f, _, hs, _, hp⟩ := exists_eventually_exact_polynomial_tests (fun _ ↦ Polynomial.leval 2)
  exact ⟨f, hs, hp⟩
