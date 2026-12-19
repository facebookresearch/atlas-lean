/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CompactNoiseThreshold
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open scoped ContDiff in
example (b : ℝ → ℝ) (hs : ContDiff ℝ ∞ b) (hp : ∀ x, 0 ≤ b x)
    (h : ∀ x, 1 ≤ |x| → b x = 0) (unit : (∫ y in (-1:ℝ)..1, b y) = 1) :=
  (compact_noise_threshold b hs hp h unit).2 2

-- Explicit goals at the non-unit scale s = 1/2: both plateaus at the band ends, the first
-- derivative with its sign and factor 1/s = 2, and the third derivative with factor
-- (-1/s)³ = -8 and the bound C/s³ = 8C.
open scoped ContDiff in
example (b : ℝ → ℝ) (hs : ContDiff ℝ ∞ b) (hp : ∀ x, 0 ≤ b x)
    (h : ∀ x, 1 ≤ |x| → b x = 0) (unit : (∫ y in (-1:ℝ)..1, b y) = 1) (u : ℝ) :
    (∫ y in (-1:ℝ)..((u - (u - 1/2)) / (1/2)), b y) = 1 ∧
    (∫ y in (-1:ℝ)..((u - (u + 1/2)) / (1/2)), b y) = 0 ∧
    (∀ x, iteratedDeriv 1 (fun x => ∫ y in (-1:ℝ)..((u - x) / (1/2)), b y) x =
      -2 * b ((u - x) / (1/2))) ∧
    ∃ C : ℝ, ∀ x, iteratedDeriv 3 (fun x => ∫ y in (-1:ℝ)..((u - x) / (1/2)), b y) x =
      -8 * iteratedDeriv 2 b ((u - x) / (1/2)) ∧
      |iteratedDeriv 3 (fun x => ∫ y in (-1:ℝ)..((u - x) / (1/2)), b y) x| ≤ 8 * C := by
  have H := compact_noise_threshold b hs hp h unit
  obtain ⟨-, -, lo, hi⟩ := H.1 u (1/2) (by norm_num)
  refine ⟨lo _ le_rfl, hi _ le_rfl, fun x => ?_, ?_⟩
  · obtain ⟨e, -⟩ := (H.2 0).choose_spec u (1/2) (by norm_num) x
    rw [e]; norm_num
  · obtain ⟨C, hC⟩ := H.2 2
    refine ⟨C, fun x => ?_⟩
    obtain ⟨e, bd⟩ := hC u (1/2) (by norm_num) x
    refine ⟨by rw [e]; norm_num, ?_⟩
    norm_num at bd
    linarith
