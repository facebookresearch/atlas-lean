/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.ExpectedGaussianMaximum
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! Tests using a genuine Gaussian product and a contrasting dependent family. -/

open ProbabilityTheory MeasureTheory Real Filter
open scoped Topology

namespace MathlibExtTest.Probability.ExpectedGaussianMaximum

private noncomputable abbrev γ := gaussianReal 0 1
private noncomputable abbrev sample := Measure.infinitePi (fun _ : ℕ => γ)

-- Taking only the odd-numbered coordinates still gives the unit limiting constant.
example : Tendsto (fun n : ℕ =>
    (∫ z : ℕ → ℝ, ⨆ i : Fin n, z (2 * i.val + 1) ∂sample) / √(2 * log n)) atTop (𝓝 1) := by
  have hind : iIndepFun (fun (i : ℕ) (z : ℕ → ℝ) => z i) sample :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  apply tendsto_expected_max_standardGaussian (P := sample) (X := fun i (z : ℕ → ℝ) => z (2*i+1))
  · intro i
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => γ) (2 * i + 1)).hasLaw
  · exact hind.precomp (g := fun i => 2 * i + 1) (by
      intro i j h
      change 2 * i + 1 = 2 * j + 1 at h
      omega)

-- Reusing one normal at every index keeps every nonempty maximum centered, unlike an iid sample.
example {n : ℕ} (hn : 0 < n) : (∫ z : ℝ, ⨆ _i : Fin n, z ∂γ) = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  simp [integral_id_gaussianReal]

#print axioms ProbabilityTheory.tendsto_expected_max_standardGaussian

end MathlibExtTest.Probability.ExpectedGaussianMaximum
