/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Drift on the coexistence line of two specialists and a generalist

Popovic and Peuckert study a Moran-type population with two specialists and a generalist in a
random environment that is in state **c** with probability `q`. In the coordinates
`d = (C − H)/N` and `m = M/N`, the mean drift has components `b_d` and `b_m`, and the line
`Γ = {d = 2q − 1}` is a line of fixed points.

This module formalizes the drift coefficients and the algebraic facts of the deterministic phase:

* `driftD q d m` and `driftM q d m`, the components `b_d` and `b_m`.
* `driftD_eq_zero_of_mem`, `driftM_eq_zero_of_mem`: every point of `d = 2q − 1` is a fixed point.
* `lyapunov_derivative`: for `φ = (d − 2q + 1)²`, `∇φ · b = −2 (1 − m − d²) (1 + d − 2q)²
  / ((1 − d)(1 + d))`.
* `lyapunov_derivative_nonpos`: that quantity is nonpositive on the triangle.
* `driftM_example`: at `q = 3/4`, `(d, m) = (1/4, 1/2)` the generalist share decreases.

The three raw covariance coefficients of §2.1 Eq. (3) and the closed form of the limiting height
on the line are also algebraic and could be defined here; leaving them out is a scope choice. The
law-of-large-numbers bound for the deterministic phase and the weak convergence of the rescaled
process to the stopped diffusion on the line need a model of the stochastic experiment, the flow
projection and the stopping boundary that this module does not contain; they are left as follow-up
work and are not stated here.

## References

* L. Popovic and L. Peuckert, "Diffusion dynamics on the coexistence subspace in a stochastic
  evolutionary game", Journal of Mathematical Biology 80 (2020) 1655–1682 (preprint
  arXiv:1802.03623), Section 2.
-/

namespace Domains.Biology.PopulationDynamics.CoexistenceLineDrift

/-- The `d`-component `b_d = −(1 − m − d²)(1 + d − 2q)/((1 + d)(1 − d))` of the mean drift.

The physical drift is the one for `|d| < 1`; at the singular corners `d = ±1` Lean's zero
division is an algebraic convention, not how the stochastic corner drift is defined.

Source: L. Popovic and L. Peuckert, "Diffusion dynamics on the coexistence subspace in a stochastic
evolutionary game", Journal of Mathematical Biology 80 (2020) 1655–1682, arXiv:1802.03623v1 §2.1,
Eq. (3) (the mean drift). -/
noncomputable def driftD (q d m : ℝ) : ℝ :=
  -((1 - m - d ^ 2) * (1 + d - 2 * q)) / ((1 + d) * (1 - d))

/-- The `m`-component `b_m = d m (1 + d − 2q)/((1 + d)(1 − d))` of the mean drift.

The physical drift is the one for `|d| < 1`; at the singular corners `d = ±1` Lean's zero
division is an algebraic convention, not how the stochastic corner drift is defined.

Source: L. Popovic and L. Peuckert, "Diffusion dynamics on the coexistence subspace in a stochastic
evolutionary game", Journal of Mathematical Biology 80 (2020) 1655–1682, arXiv:1802.03623v1 §2.1,
Eq. (3) (the mean drift). -/
noncomputable def driftM (q d m : ℝ) : ℝ :=
  d * m * (1 + d - 2 * q) / ((1 + d) * (1 - d))

/-- **Every point of the line `d = 2q − 1` is a fixed point of `b_d`.**

Source: L. Popovic and L. Peuckert, Journal of Mathematical Biology 80 (2020) 1655–1682,
arXiv:1802.03623v1 §2.2, Proposition 1 (the line of fixed points). -/
theorem driftD_eq_zero_of_mem {q d m : ℝ} (h : d = 2 * q - 1) : driftD q d m = 0 := by
  have : 1 + d - 2 * q = 0 := by rw [h]; ring
  simp [driftD, this]

/-- **Every point of the line `d = 2q − 1` is a fixed point of `b_m`.**

Source: L. Popovic and L. Peuckert, Journal of Mathematical Biology 80 (2020) 1655–1682,
arXiv:1802.03623v1 §2.2, Proposition 1 (the line of fixed points). -/
theorem driftM_eq_zero_of_mem {q d m : ℝ} (h : d = 2 * q - 1) : driftM q d m = 0 := by
  have : 1 + d - 2 * q = 0 := by rw [h]; ring
  simp [driftM, this]

/-- **The Lyapunov derivative.** For `φ = (d − 2q + 1)²`, whose gradient is `(2 (d − 2q + 1), 0)`,
`∇φ · b = −2 (1 − m − d²) (1 + d − 2q)² / ((1 − d)(1 + d))` when `|d| ≠ 1`.

Source: L. Popovic and L. Peuckert, Journal of Mathematical Biology 80 (2020) 1655–1682,
arXiv:1802.03623v1 §2.2, Proposition 1 (the Lyapunov function). -/
theorem lyapunov_derivative {q d m : ℝ} (h1 : 1 + d ≠ 0) (h2 : 1 - d ≠ 0) :
    2 * (d - 2 * q + 1) * driftD q d m + 0 * driftM q d m
      = -2 * (1 - m - d ^ 2) * (1 + d - 2 * q) ^ 2 / ((1 - d) * (1 + d)) := by
  unfold driftD
  field_simp
  ring

/-- For `−1 < d < 1` and `m ≤ 1 − d²` the Lyapunov derivative is nonpositive. This region is larger
than the feasible triangle `|d| + m ≤ 1`, `m ≥ 0`, which it contains away from `d = ±1` because
`d² ≤ |d|`; no hypothesis `m ≥ 0` is needed. The pointwise inequality gives that `φ` is
nonincreasing along a differentiable solution by the chain rule; the flow itself is not formalized
here.

Derived here from `lyapunov_derivative`.

Source: L. Popovic and L. Peuckert, Journal of Mathematical Biology 80 (2020) 1655–1682,
arXiv:1802.03623v1 §2.2, Proposition 1. -/
theorem lyapunov_derivative_nonpos {q d m : ℝ} (hd1 : -1 < d) (hd2 : d < 1)
    (hm : 1 - m - d ^ 2 ≥ 0) :
    2 * (d - 2 * q + 1) * driftD q d m + 0 * driftM q d m ≤ 0 := by
  have h1 : 1 + d ≠ 0 := by linarith
  have h2 : 1 - d ≠ 0 := by linarith
  rw [lyapunov_derivative h1 h2]
  have hp : 0 < (1 - d) * (1 + d) := mul_pos (by linarith) (by linarith)
  have hn : 0 ≤ (1 - m - d ^ 2) * (1 + d - 2 * q) ^ 2 := mul_nonneg hm (sq_nonneg _)
  rw [div_nonpos_iff]
  right
  exact ⟨by nlinarith [hn], hp.le⟩

/-- **The generalist share can decrease.** At `q = 3/4`, `(d, m) = (1/4, 1/2)` the component `b_m`
equals `−1/30 < 0`, so `m` is not nondecreasing along trajectories for every start. This refutes the
claim that `m` never decreases, not monotonicity in either direction.

Derived here: the numerical instance.

Source: L. Popovic and L. Peuckert, Journal of Mathematical Biology 80 (2020) 1655–1682,
arXiv:1802.03623v1 §2.1, Eq. (3) for the formula of `b_m`, and §2.2, Proposition 1 for the
source's contrary claim that `m` never decreases. -/
theorem driftM_example : driftM (3 / 4) (1 / 4) (1 / 2) = -1 / 30 := by
  unfold driftM
  norm_num

end Domains.Biology.PopulationDynamics.CoexistenceLineDrift
