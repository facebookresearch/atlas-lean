/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ViscositySolution.PeriodicTimeComparison

@[expose] public section

open Set MathlibExt.Analysis.ViscositySolution

namespace MathlibExtTest.Analysis.ViscositySolution.PeriodicTimeComparison

/-- `timeOp H` evaluates a time–space derivative against the Hamiltonian at the space point. -/
example (H : ℝ → ℝ → ℝ) (z : ℝ × ℝ) (r : ℝ) (D : (ℝ × ℝ) →L[ℝ] ℝ) :
    timeOp H z r D = D (1, 0) - H z.2 (D (0, 1)) := rfl

/-- Non-vacuity of the periodic comparison principle: for `∂ₜw = 0`, the constants `0` and `1`
are a subsolution and a supersolution, and the comparison gives `0 ≤ 1` on `[0, 1] × ℝ`. -/
example (z : ℝ × ℝ) (hz : z.1 ∈ Icc (0 : ℝ) 1) : (fun _ : ℝ × ℝ => (0 : ℝ)) z ≤ 1 := by
  have hΩ : IsOpen {z : ℝ × ℝ | z.1 ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_fst
  have hsol : ∀ c : ℝ, IsViscositySolution (timeOp fun _ _ => 0) {z : ℝ × ℝ | z.1 ∈ Ioo 0 1}
      (fun _ => c) := fun c =>
    (isViscositySolution_iff_of_contDiff hΩ contDiff_const).2 fun x _ => by simp [timeOp]
  exact le_of_periodic_timeOp (T := 1) (fun _ _ => 0) (fun _ => ⟨0, fun _ _ _ _ => by simp⟩)
    continuousOn_const continuousOn_const (fun _ _ => rfl) (fun _ _ => rfl)
    ⟨0, fun _ _ _ _ => by simp⟩ (hsol 0).1 (hsol 1).2 (fun _ => zero_le_one) z hz

end MathlibExtTest.Analysis.ViscositySolution.PeriodicTimeComparison
