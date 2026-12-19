/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Demography.AgeStructuredPatchPersistence
import Mathlib.Tactic.NormNum

/-!
# Tests for the scalar characteristic equation
-/

open Domains.Biology.Demography.AgeStructuredPatchPersistence

-- With `E a = 1/2`, `G a = 1/4` and `ρ = 2` the profile is `(2 · 1/2)/(1 + 2 · 1/4) = 2/3`; a
-- version that drops the density factor `1 + ρ G` would give `1`.
example : profile 2 (fun _ => 1 / 2) (fun _ => 1 / 4) 0 = 2 / 3 := by
  unfold profile; norm_num

-- Doubling the newborns from `2` to `4` lowers the per-newborn profile from `1/3` to `1/4`.
example : profile 4 (fun _ => 1 / 2) (fun _ => 1 / 4) 0 / 4 <
    profile 2 (fun _ => 1 / 2) (fun _ => 1 / 4) 0 / 2 :=
  profile_div_strictAntiOn (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Strict sublinearity at `θ = 1/2`, `ρ = 4`: `1/2 · 1 < 2/3`.
example : (1 / 2 : ℝ) * profile 4 (fun _ => 1 / 2) (fun _ => 1 / 4) 0 <
    profile (1 / 2 * 4) (fun _ => 1 / 2) (fun _ => 1 / 4) 0 :=
  profile_sublinear (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- The profile starts at `ρ` when `E 0 = 1` and `G 0 = 0`.
example : profile 3 (fun a => 1 - a) (fun a => a) 0 = 3 := profile_zero (by norm_num) (by norm_num)

-- The level crossing for `r ρ = 2/(1 + ρ)`: `r 0 = 2 > 1`, and the crossing is at `ρ = 1`.
example : ∃ ρ : ℝ, 0 < ρ ∧ (fun x : ℝ => 2 / (1 + x)) ρ = 1 := by
  refine ⟨1, one_pos, ?_⟩; norm_num

-- The dichotomy theorem itself, on `r ρ = c/(1 + ρ)`: its hypotheses hold for every `c > 0`, and
-- the positive solution exists exactly when `c > 1`.
private theorem hyps (c : ℝ) (hc : 0 < c) :
    ContinuousOn (fun x : ℝ => c / (1 + x)) (Set.Ici 0) ∧
      StrictAntiOn (fun x : ℝ => c / (1 + x)) (Set.Ici 0) ∧
      Filter.Tendsto (fun x : ℝ => c / (1 + x)) Filter.atTop (nhds 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_
    intro x hx
    have : (0 : ℝ) ≤ x := hx
    positivity
  · intro a ha b hb hab
    have ha' : (0 : ℝ) ≤ a := ha
    exact div_lt_div_of_pos_left hc (by positivity) (by linarith)
  · exact tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id)

example : ∃ ρ : ℝ, 0 < ρ ∧ (fun x : ℝ => 3 / (1 + x)) ρ = 1 := by
  obtain ⟨h1, h2, h3⟩ := hyps 3 (by norm_num)
  exact (exists_pos_fixed_iff h1 h2 h3).mpr (by norm_num)

example : ¬ ∃ ρ : ℝ, 0 < ρ ∧ (fun x : ℝ => (1 / 3) / (1 + x)) ρ = 1 := by
  obtain ⟨h1, h2, h3⟩ := hyps (1 / 3) (by norm_num)
  rw [exists_pos_fixed_iff h1 h2 h3]
  norm_num

-- Uniqueness: two solutions of `3/(1 + ρ) = 1` coincide (both are `2`).
example {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁) (h2 : 0 ≤ ρ₂) (e1 : 3 / (1 + ρ₁) = 1) (e2 : 3 / (1 + ρ₂) = 1) :
    ρ₁ = ρ₂ :=
  fixed_unique (hyps 3 (by norm_num)).2.1 h1 h2 e1 e2

-- At the threshold `r 0 = 1` itself, `1/(1 + ρ) = 1` has no strictly positive solution (it meets
-- the level only at `ρ = 0`).
example : ¬ ∃ ρ : ℝ, 0 < ρ ∧ (fun x : ℝ => 1 / (1 + x)) ρ = 1 := by
  obtain ⟨h1, h2, h3⟩ := hyps 1 (by norm_num)
  rw [exists_pos_fixed_iff h1 h2 h3]
  norm_num
