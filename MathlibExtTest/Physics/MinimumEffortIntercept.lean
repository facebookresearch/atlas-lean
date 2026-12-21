/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.MinimumEffortIntercept

import Mathlib.Tactic.NormNum

public section

/-!
# Tests for minimum-effort interception

Nondegenerate examples of
`WantedExt.Physics.minimumEffort_intercept_proportionalNavigation` use horizon `[0, 2]`,
initial displacement and velocity `1`, and target acceleration `2`, so the initial
zero-effort miss is `7`. They cover navigation ratios `1 / 2`, `3`, and `4`, including
weighted optimality and uniqueness, trajectory derivatives, feedback, ordinary
square-integrability, bounded command, and the diverging terminal weight.

Source: S. He and C.-H. Lee, "Optimality of error dynamics in missile guidance problems",
Journal of Guidance, Control, and Dynamics 41(7), 1624–1633 (2018), Section IV.A,
equations (35)–(39).
-/

open Set Filter MeasureTheory WantedExt.Physics
open scoped Topology

namespace MathlibExtTest.Physics.MinimumEffortIntercept

example :
    let u : ℝ → ℝ := fun t => (1 / 2 : ℝ) * 7 * (2 - t) ^ ((1 / 2 : ℝ) - 2) /
      (2 : ℝ) ^ (1 / 2 : ℝ)
    InterceptAdmissible 0 2 (1 / 2) u ∧ interceptDisplacement 0 1 1 2 u 2 = 0 := by
  have h := minimumEffort_intercept_proportionalNavigation 0 2 1 1 2 (1 / 2)
    (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact ⟨h.1, h.2.1⟩

example (u : ℝ → ℝ) (ha : InterceptAdmissible 0 2 (1 / 2) u)
    (hm : interceptDisplacement 0 1 1 2 u 2 = 0) :
    let a : ℝ → ℝ := fun t => (1 / 2 : ℝ) * 7 * (2 - t) ^ ((1 / 2 : ℝ) - 2) /
      (2 : ℝ) ^ (1 / 2 : ℝ)
    interceptEffort 0 2 (1 / 2) a ≤ interceptEffort 0 2 (1 / 2) u ∧
      (interceptEffort 0 2 (1 / 2) u = interceptEffort 0 2 (1 / 2) a ↔
        u =ᵐ[volume.restrict (Icc 0 2)] a) := by
  have h := minimumEffort_intercept_proportionalNavigation 0 2 1 1 2 (1 / 2)
    (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h.2.2.2.1 u ha hm

example (u : ℝ → ℝ) (ha : InterceptAdmissible 0 2 3 u) :
    interceptDisplacement 0 1 1 2 u 2 = 0 ↔ ∫ t in Icc 0 2, (2 - t) * u t = 7 := by
  have h := minimumEffort_intercept_proportionalNavigation 0 2 1 1 2 3
    (by norm_num) (by norm_num)
  have r := h.2.2.1 u ha
  norm_num at r
  exact r

example :
    let u : ℝ → ℝ := fun t => 21 * (2 - t) / 8
    let z : ℝ → ℝ := interceptZeroEffortMiss 0 2 1 1 2 u
    HasDerivAt (interceptDisplacement 0 1 1 2 u) (interceptVelocity 0 1 2 u 1) 1 ∧
      HasDerivAt (interceptVelocity 0 1 2 u) (2 - u 1) 1 ∧
      HasDerivAt z (-(2 - 1) * u 1) 1 ∧ HasDerivAt z (-3 * z 1 / (2 - 1)) 1 := by
  have h := minimumEffort_intercept_proportionalNavigation 0 2 1 1 2 3
    (by norm_num) (by norm_num)
  have r := h.2.2.2.2.1 1 ⟨by norm_num, by norm_num⟩
  norm_num at r ⊢
  exact r

example :
    let u : ℝ → ℝ := fun t => 21 * (2 - t) / 8
    let z : ℝ → ℝ := interceptZeroEffortMiss 0 2 1 1 2 u
    u 1 = 3 * z 1 / (2 - 1) ^ (2 : ℕ) ∧
      z 1 = 7 * (((2 - 1) / 2 : ℝ) ^ (3 : ℕ)) ∧
      z 1 / (2 - 1) ^ (3 : ℕ) = 7 / (2 : ℝ) ^ (3 : ℕ) := by
  have h := minimumEffort_intercept_proportionalNavigation 0 2 1 1 2 3
    (by norm_num) (by norm_num)
  have r := h.2.2.2.2.2.1 1 ⟨by norm_num, by norm_num⟩
  norm_num at r ⊢
  exact r

example (u : ℝ → ℝ) :
    InterceptAdmissible 0 2 3 u ↔ MemLp u 2 (volume.restrict (Icc 0 2)) := by
  have h := minimumEffort_intercept_proportionalNavigation 0 2 1 1 2 3
    (by norm_num) (by norm_num)
  exact (h.2.2.2.2.2.2.2.1 rfl).1 u

example (u : ℝ → ℝ) :
    interceptEffort 0 2 3 u = 1 / 2 * ∫ t in Icc 0 2, u t ^ 2 := by
  have h := minimumEffort_intercept_proportionalNavigation 0 2 1 1 2 3
    (by norm_num) (by norm_num)
  exact (h.2.2.2.2.2.2.2.1 rfl).2.1 u

example :
    let u : ℝ → ℝ := fun t => 21 * (2 - t) / 8
    (∃ B : ℝ, ∀ t ∈ Icc 0 2, |u t| ≤ B) ∧ Tendsto u (𝓝[<] 2) (𝓝 0) := by
  have h := minimumEffort_intercept_proportionalNavigation 0 2 1 1 2 3
    (by norm_num) (by norm_num)
  have r := (h.2.2.2.2.2.2.2.1 rfl).2.2.2.2
  norm_num at r ⊢
  exact r

example :
    let u : ℝ → ℝ := fun t => 28 * (2 - t) ^ (2 : ℕ) / 16
    Tendsto (fun t : ℝ => 1 / (2 - t) ^ (1 : ℝ)) (𝓝[<] 2) atTop ∧
      Tendsto u (𝓝[<] 2) (𝓝 0) := by
  have h := minimumEffort_intercept_proportionalNavigation 0 2 1 1 2 4
    (by norm_num) (by norm_num)
  have r := h.2.2.2.2.2.2.2.2 (by norm_num)
  norm_num at r ⊢
  exact r

example :
    Tendsto (interceptZeroEffortMiss 0 2 1 1 2
      (fun t => 28 * (2 - t) ^ (2 : ℕ) / 16)) (𝓝[<] 2) (𝓝 0) := by
  have h := minimumEffort_intercept_proportionalNavigation 0 2 1 1 2 4
    (by norm_num) (by norm_num)
  have r := h.2.2.2.2.2.2.1
  norm_num at r ⊢
  exact r

end MathlibExtTest.Physics.MinimumEffortIntercept
