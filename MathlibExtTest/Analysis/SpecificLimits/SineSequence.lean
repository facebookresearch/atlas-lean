/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecificLimits.SineSequence

open Real Filter Set Topology

example : Tendsto (fun n : ℕ => sin (n * π)) atTop (𝓝 0) :=
  tendsto_sin_nat_mul_iff.mpr ⟨⟨1, by simp⟩, rfl⟩

example : ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => sin (n * (π / 2))) atTop (𝓝 L) := by
  rintro ⟨_, h⟩
  have hz := sin_eq_zero_iff.mpr (tendsto_sin_nat_mul_iff.mp h).1
  simp at hz

example : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => sin (n * x)) (fun _ => 0) atTop
    (Set.range fun k : ℤ => (k : ℝ) * π) := by
  apply (tendstoUniformlyOn_sin_nat_mul_zero_iff _).mpr
  exact fun _ h => h

example : ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => sin (n * x)) (fun _ => 0) atTop
    ({π / 2} : Set ℝ) := by
  intro h
  have hz := sin_eq_zero_iff.mpr ((tendstoUniformlyOn_sin_nat_mul_zero_iff _).mp h _ rfl)
  simp at hz

-- A proposed pointwise limit on the closed unit interval fails at an interior point.
example : ¬ ∃ g : ℝ → ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
    Tendsto (fun n : ℕ => sin (n * x)) atTop (𝓝 (g x)) := by
  rintro ⟨g, hg⟩
  obtain ⟨x, hx, hbad⟩ := exists_sine_divergence_in_Ioo (a := 0) (b := 1) zero_lt_one
  exact hbad ⟨g x, hg x (Ioo_subset_Icc_self hx)⟩
