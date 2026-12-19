/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.DirectionalMinimax

open DirectionalMinimax Real Set
open scoped ContDiff

local notation "F" => (fun p : ℝ × ℝ =>
  (Prod.fst p) ^ 2 * Prod.snd p / ((Prod.fst p) ^ 2 + (Prod.snd p) ^ 2))

-- Lebl II, Exercise 8.3.6(a–d): the actual coordinate partials and all Euclidean unit directions.
example : (∀ x y : ℝ, DifferentiableAt ℝ (fun s => F (s, y)) x ∧
      DifferentiableAt ℝ (fun s => F (x, s)) y) ∧
    (∀ p v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 = 1 → LineDifferentiableAt ℝ F p v) ∧
    ContinuousAt F 0 ∧ ¬ DifferentiableAt ℝ F 0 := by
  obtain ⟨hc, hs, hd, -, hn⟩ := directional_data
  refine ⟨?_, fun p v _ => hd p v, hc.continuousAt, hn⟩
  intro x y; by_cases h : (x, y) = (0 : ℝ × ℝ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  · have H := (hs (x, y) h).differentiableAt (by simp)
    exact ⟨DifferentiableAt.comp (f := fun t : ℝ => (t, y)) x (g := F) H (by fun_prop),
      DifferentiableAt.comp (f := fun t : ℝ => (x, t)) y (g := F) H (by fun_prop)⟩

-- On the diagonal the derivative is nonzero although both coordinate derivatives at zero vanish.
example : HasLineDerivAt ℝ F (1 / 2) 0 (1, 1) ∧
    HasLineDerivAt ℝ F 0 0 (1, 0) ∧ HasLineDerivAt ℝ F 0 0 (0, 1) := by
  have h := directional_data.2.2.2.1
  exact ⟨by convert h (1, 1) using 1; norm_num, by simpa using h (1, 0), by simpa using h (0, 1)⟩

-- Scaling the circle changes the error but not the best linear map. On radius two, it is 1/2.
example (a b : ℝ) : (∀ x y : ℝ, x ^ 2 + y ^ 2 = 4 → |F (x, y) - (a*x+b*y)| ≤ 1/2) ↔
    a = 0 ∧ b = 1/4 := by
  convert (circle_minimax (r := 2) (by norm_num)).2 a b using 1; norm_num

-- A uniform error of 0.26 pins the vertical coefficient to [0.23,0.26].
example (a b : ℝ) (h : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → |F (x, y) - (a*x+b*y)| ≤ 26/100) :
    23/100 ≤ b ∧ b ≤ 26/100 := by
  have H := coefficient_stability (a := a) (b := b) (ε := 1/100) (by convert h using 1; norm_num)
  constructor <;> linarith [H.2.1, H.2.2]
