/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.BaireLocalBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

open Set Filter Topology

-- `x / (n + 1)` tends to zero everywhere, though no single bound holds on the whole line.
example : ∃ a b M : ℝ, a < b ∧ ∀ x ∈ Ioo a b, ∀ n : ℕ, |x / ((n : ℝ) + 1)| ≤ M :=
  BaireLocalBound.exists_Ioo_forall_abs_le (f := fun n x ↦ x / ((n : ℝ) + 1))
    (fun n ↦ by fun_prop (disch := positivity)) fun x ↦
    ⟨0, by simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul x)⟩

-- The Baire-space version on the plane, for the pointwise bounded family
-- `n * min |x| (1 / (n + 1))`.
example : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧
    ∃ M, ∀ p ∈ U, ∀ n : ℕ, |(n : ℝ) * min |p.1| (1 / ((n : ℝ) + 1))| ≤ M :=
  BaireLocalBound.exists_isOpen_forall_abs_le (fun n ↦ by fun_prop) fun p ↦ ⟨1, fun n ↦ by
    have h0 : 0 ≤ min |p.1| (1 / ((n : ℝ) + 1)) := le_min (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (mul_nonneg n.cast_nonneg h0)]
    calc (n : ℝ) * min |p.1| (1 / ((n : ℝ) + 1)) ≤ (n : ℝ) * (1 / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) n.cast_nonneg
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          linarith⟩
