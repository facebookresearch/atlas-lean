/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.QuadraticPaths

open Cslib.Algorithms.Lean.Geometry.AlgebraicComputationTree QuadraticPaths

-- The equality z*x=x alone would incorrectly allow x=0. Verify the projected solution set
-- excludes exactly that input, even though both numerator and denominator vanish there.
private def divideSelf : Program 1 0 := .compute (.binary .div (.inl 0) (.inl 0)) (.leaf true)

example : ∃ F : (Fin 1 → Bool) → Option (List (Constraint (Fin 1 ⊕ (Fin 1 × Bool)))),
    ∀ x : Fin 1 → ℝ, (x 0 ≠ 0 ↔ ∃ b w cs, F b = some cs ∧ ∀ c ∈ cs, Holds (Sum.elim x w) c) := by
  obtain ⟨F, _, hF⟩ := exists_quadratic_path_systems divideSelf 1 true
  refine ⟨F, fun x ↦ Iff.trans ⟨?_, ?_⟩ (hF x)⟩
  · intro hx
    exact ⟨2, le_rfl, .compute (.binary (.div _ _ hx)) (.leaf ..)⟩
  · rintro ⟨_, _, run⟩
    cases run with
    | compute hop _ => cases hop with | binary h => cases h; assumption

-- A program cannot reach the negative branch after a principal square root.
private def rootSign : Program 1 0 :=
  .compute (.sqrt (.inl 0)) (.branch .nonneg (.inr 0) (.leaf true) (.leaf false))

example (x : Fin 1 → ℝ) (k : ℕ) : ¬ rootSign.Evaluates x Fin.elim0 false k := by
  intro run
  cases run with
  | compute hop hr =>
    cases hop with
    | sqrt ha =>
      cases hr with
      | yes _ leaf => cases leaf
      | no h _ => exact h (.nonneg (Real.sqrt_nonneg _))

-- A leaf needs no auxiliary variables and no internal-step budget.
example (b : Bool) (x : Fin 0 → ℝ) :
    ∃ k ≤ 0 + 1, (Program.leaf (n := 0) b).Evaluates x (m := 0) Fin.elim0 b k :=
  ⟨1, le_rfl, .leaf ..⟩
