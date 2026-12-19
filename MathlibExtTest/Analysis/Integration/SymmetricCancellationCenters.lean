/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.SymmetricCancellationCenters
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Real intervalIntegral

-- Both parts of Lebl's exercise at center zero: odd cancellation and the even doubling rule.
example {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : 0 < a) :
    ((∀ x, f (-x) = -f x) → (∫ t in -a..a, f t) = 0) ∧
    ((∀ x, f (-x) = f x) → (∫ t in -a..a, f t) = 2 * ∫ t in (0 : ℝ)..a, f t) := by
  constructor
  · intro h
    have h₀ := (forall_symmetric_integral_eq_zero_iff hf 0).mpr (by simpa using h) a ha
    simpa using h₀
  · intro h
    have he := integral_comp_neg (a := (0 : ℝ)) (b := a) (f := f)
    simp_rw [h] at he
    rw [neg_zero] at he
    have hs := integral_add_adjacent_intervals (μ := volume) (hf.intervalIntegrable (-a) 0)
      (hf.intervalIntegrable 0 a)
    linarith

-- The identity has exactly one center. The lattice theorem must allow zero spacing here.
example : ∃ h : ℝ, h = 0 ∧ ∀ c : ℝ,
    (∀ r : ℝ, 0 < r → (∫ t in c - r..c + r, t) = 0) ↔ ∃ k : ℤ, c = 0 + k * h := by
  have h₀ := (forall_symmetric_integral_eq_zero_iff (f := id) continuous_id 0).mpr (by simp)
  have hn : (id : ℝ → ℝ) ≠ 0 := fun e => one_ne_zero (congrFun e (1 : ℝ))
  obtain ⟨h, _, hc⟩ := symmetric_integral_centers_eq_lattice continuous_id hn h₀
  have hh := (hc h).mpr ⟨1, by simp⟩
  have hz := (forall_symmetric_integral_eq_zero_iff continuous_id h).mp hh h
  change 2 * h - h = -h at hz
  exact ⟨h, by linarith, hc⟩

-- Sine has genuinely spaced centers: they are exactly the integer multiples of π.
example (c : ℝ) : (∀ r : ℝ, 0 < r → (∫ t in c - r..c + r, sin t) = 0) ↔
    ∃ k : ℤ, c = k * π := by
  rw [forall_symmetric_integral_eq_zero_iff continuous_sin]
  constructor
  · intro h
    have hh := h c
    rw [show 2 * c - c = c by ring] at hh
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp (show sin c = 0 by linarith)
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩ x
    rw [show 2 * (k * π) - x = -x + k * (2 * π) by ring, sin_add_int_mul_two_pi, sin_neg]

-- A nonzero constant has no center; the zero function has every point as a center.
example (c : ℝ) : (¬ ∀ r : ℝ, 0 < r → (∫ _ in c - r..c + r, (1 : ℝ)) = 0) ∧
    (∀ r : ℝ, 0 < r → (∫ _ in c - r..c + r, (0 : ℝ)) = 0) := by
  constructor
  · intro h
    have h' := (forall_symmetric_integral_eq_zero_iff (f := fun _ => (1 : ℝ))
      continuous_const c).mp h c
    norm_num at h'
  · simp
