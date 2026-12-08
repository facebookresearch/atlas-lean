/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic

@[expose] public section

set_option autoImplicit false

namespace CubicTimeScalingJointPath

/-- A general cubic polynomial in `t` with the given coefficients. -/
noncomputable def cubicPoly (a₀ a₁ a₂ a₃ t : ℝ) : ℝ :=
  a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3

/-- The cubic time scaling `s(t) = 3t²/T² - 2t³/T³` over a duration `T`. -/
noncomputable def cubicScaling (T t : ℝ) : ℝ :=
  3 * t ^ 2 / T ^ 2 - 2 * t ^ 3 / T ^ 3

/-- The velocity profile `ṡ(t) = 6t/T² - 6t²/T³` of the cubic time scaling. -/
noncomputable def cubicScalingVel (T t : ℝ) : ℝ :=
  6 * t / T ^ 2 - 6 * t ^ 2 / T ^ 3

/-- The acceleration profile `s̈(t) = 6/T² - 12t/T³` of the cubic time scaling. -/
noncomputable def cubicScalingAcc (T t : ℝ) : ℝ :=
  6 / T ^ 2 - 12 * t / T ^ 3

/-- Straight-line joint trajectory: joint `i` moves from `θs i` to `θe i` along the
cubic time scaling over duration `T`. -/
noncomputable def jointTraj {n : ℕ} (θs θe : Fin n → ℝ) (T : ℝ) (i : Fin n)
    (t : ℝ) : ℝ :=
  θs i + cubicScaling T t * (θe i - θs i)

/-- Joint-velocity profile of the cubic-scaled straight-line motion. -/
noncomputable def jointVel {n : ℕ} (θs θe : Fin n → ℝ) (T : ℝ) (i : Fin n)
    (t : ℝ) : ℝ :=
  cubicScalingVel T t * (θe i - θs i)

/-- Joint-acceleration profile of the cubic-scaled straight-line motion. -/
noncomputable def jointAcc {n : ℕ} (θs θe : Fin n → ℝ) (T : ℝ) (i : Fin n)
    (t : ℝ) : ℝ :=
  cubicScalingAcc T t * (θe i - θs i)

/-- Minimal feasible duration `max_i max (3|Δᵢ|/(2vᵢ), √(6|Δᵢ|/aᵢ))` for joint
velocity limits `v` and acceleration limits `a`. -/
noncomputable def minFeasibleDuration {n : ℕ} (θs θe : Fin n → ℝ)
    (v a : Fin n → ℝ) (hn : 0 < n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i =>
    max (3 * |θe i - θs i| / (2 * v i)) (Real.sqrt (6 * |θe i - θs i| / a i))

/-- **Cubic time scaling of a straight-line joint path.** For `n` joints moving from
`θs` to `θe` over a duration `T > 0`, the only cubic time scaling with `s(0) = 0`,
`ṡ(0) = 0`, `s(T) = 1` and `ṡ(T) = 0` is `s(t) = 3t²/T² - 2t³/T³`, and it is
nondecreasing on `[0, T]`. Each joint velocity equals `(6t/T² - 6t²/T³)Δᵢ` with
maximal absolute value `3|Δᵢ|/(2T)` at `t = T/2`, and each joint acceleration equals
`(6/T² - 12t/T³)Δᵢ` with maximal absolute value `6|Δᵢ|/T²` at `t = 0` and `t = T`.
Given joint limits `vᵢ > 0` and `aᵢ > 0`, the motion respects them on `[0, T]` if and
only if `T` is at least `maxᵢ max (3|Δᵢ|/(2vᵢ), √(6|Δᵢ|/aᵢ))`.

Joints are indexed by `Fin n` with `0 < n` (supplied: the page's `ℝⁿ` needs at least
one joint for the maximum over `i`).

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and
Control*, Cambridge University Press, 2017 (`http://modernrobotics.org`), Section
9.2.2.1, third-order polynomial time scaling (pp. 329–330). -/
theorem_wanted cubic_time_scaling_joint_path
    (n : ℕ) (hn : 0 < n)
    (θs θe : Fin n → ℝ) (T : ℝ) (hT : 0 < T) :
    (cubicScaling T 0 = 0 ∧ deriv (cubicScaling T) 0 = 0 ∧
      cubicScaling T T = 1 ∧ deriv (cubicScaling T) T = 0 ∧
      (∀ a₀ a₁ a₂ a₃ : ℝ,
        (cubicPoly a₀ a₁ a₂ a₃ 0 = 0 ∧ deriv (cubicPoly a₀ a₁ a₂ a₃) 0 = 0 ∧
          cubicPoly a₀ a₁ a₂ a₃ T = 1 ∧ deriv (cubicPoly a₀ a₁ a₂ a₃) T = 0) →
        a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 3 / T ^ 2 ∧ a₃ = -2 / T ^ 3)) ∧
    MonotoneOn (cubicScaling T) (Set.Icc 0 T) ∧
    (∀ (i : Fin n) (t : ℝ), deriv (jointTraj θs θe T i) t = jointVel θs θe T i t) ∧
    (∀ i : Fin n,
      (∀ t ∈ Set.Icc 0 T, |jointVel θs θe T i t| ≤ 3 / (2 * T) * |θe i - θs i|) ∧
      |jointVel θs θe T i (T / 2)| = 3 / (2 * T) * |θe i - θs i|) ∧
    (∀ (i : Fin n) (t : ℝ), deriv (jointVel θs θe T i) t = jointAcc θs θe T i t) ∧
    (∀ i : Fin n,
      (∀ t ∈ Set.Icc 0 T, |jointAcc θs θe T i t| ≤ 6 / T ^ 2 * |θe i - θs i|) ∧
      |jointAcc θs θe T i 0| = 6 / T ^ 2 * |θe i - θs i| ∧
      |jointAcc θs θe T i T| = 6 / T ^ 2 * |θe i - θs i|) ∧
    ∀ (v a : Fin n → ℝ), (∀ i, 0 < v i) → (∀ i, 0 < a i) →
      ((∀ (i : Fin n), ∀ t ∈ Set.Icc 0 T,
        |deriv (jointTraj θs θe T i) t| ≤ v i ∧
          |deriv (jointVel θs θe T i) t| ≤ a i) ↔
        minFeasibleDuration θs θe v a hn ≤ T)

end CubicTimeScalingJointPath
