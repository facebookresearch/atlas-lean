/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.SteadySourcePoisson

/-!
# Tests for the Poisson counts from a steady source
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set WantedExt.Physics

namespace DomainsTest.Physics.SteadySourcePoisson

/-- The closed form also holds at a negative rate and time: `W₁(2)` at rate `-1` is `-2 e²`. -/
example : steadySourceCounts (-1) 1 2 = -2 * Real.exp 2 := by
  rw [steadySourceCounts_eq]
  norm_num

/-- At rate `1` and time `1` the two-count member is `e⁻¹ / 2`. -/
example : steadySourceCounts 1 2 1 = Real.exp (-1) / 2 := by
  rw [steadySourceCounts_eq]
  norm_num
  ring

/-- The uniqueness theorem applies at rate zero, where the chain is `1, 0, 0, …`. -/
example (V : ℕ → ℝ → ℝ) (hcont : ∀ n, ContinuousOn (V n) (Ici 0))
    (hderiv₀ : ∀ t, 0 < t → HasDerivAt (V 0) (-0 * V 0 t) t)
    (hderiv : ∀ n t, 0 < t → HasDerivAt (V (n + 1)) (0 * (V n t - V (n + 1) t)) t)
    (hinit₀ : V 0 0 = 1) (hinit : ∀ n, V (n + 1) 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    V 0 t = 1 ∧ V 3 t = 0 := by
  refine ⟨?_, ?_⟩
  · rw [steadySourceCounts_unique hcont hderiv₀ hderiv hinit₀ hinit 0 ht, steadySourceCounts_eq]
    simp
  · rw [steadySourceCounts_unique hcont hderiv₀ hderiv hinit₀ hinit 3 ht, steadySourceCounts_eq]
    simp

/-- At rate `2` and time `1` the mean `2` is an integer, so the counts `1` and `2` are equally
likely and `4` is less likely than `2`. -/
example : steadySourceCounts 2 1 1 = steadySourceCounts 2 2 1 ∧
    steadySourceCounts 2 4 1 < steadySourceCounts 2 2 1 := by
  have h := (steadySource_poissonLaw.{0} (rate := 2) (by norm_num)).2.2.1 1 (by norm_num)
  have h2 := h.2.2 2 (by norm_num) (by norm_num)
  exact ⟨h2.1, h2.2 4 (by norm_num) (by norm_num)⟩

end DomainsTest.Physics.SteadySourcePoisson
