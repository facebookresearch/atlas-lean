/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Interval.Set.Basic
public import WantedExt.Physics.RobotForwardDynamicsWanted

/-! # Joint torque limits as intervals of path acceleration -/

open Matrix Set

namespace WantedExt.Physics

/-- At a fixed position `s` on an `n`-joint path `q`, assume that `q` and its path derivative
are differentiable at `s`. Let `v ≥ 0` be the path speed and let each actuator have ordered
torque bounds `τmin i ≤ τmax i`. With the dynamics `τ = M(q) q̈ + h(q, q̇)`, use
`q̇ = v • q_s` and `q̈ = u • q_s + v² • q_ss`, where `q_s = q'(s)` and `q_ss = q''(s)`.
Then `τ(u) = u • A + B`, with `A = M(q(s)) q_s` and
`B = M(q(s)) (v² • q_ss) + h(q(s), v • q_s)`.

For actuator `i`, the accelerations satisfying its torque bounds form the closed interval
`[(τmin i - B i) / A i, (τmax i - B i) / A i]` if `A i > 0`, and the closed interval
with those endpoints reversed if `A i < 0`. If `A i = 0`, every real acceleration is allowed
when `B i` satisfies both torque bounds, and none is allowed otherwise. The feasible
accelerations are the intersection of these actuator sets; membership is equivalent to
satisfying every inequality `τmin i ≤ A i * u + B i ≤ τmax i`.

This is a pointwise characterization for arbitrary mass-matrix and lumped-force maps.
The feasible set may be empty.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
Cambridge University Press (2017), Section 9.4, "Time-Optimal Time Scaling", (9.32)–(9.36), for
the dynamics `M(θ)θ̈ + c(θ, θ̇) + g(θ)` with `c` quadratic in the velocity. The statement for an
arbitrary lumped force `h`, and the zero-coefficient case, which follows by testing the torque
inequality without division, are this formalization's. -/
public theorem_wanted joint_torque_limits_path_acceleration {n : ℕ}
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (h : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (q : ℝ → Fin n → ℝ) (s v : ℝ)
    (hq : DifferentiableAt ℝ q s) (hqs : DifferentiableAt ℝ (deriv q) s)
    (hv : 0 ≤ v) (τmin τmax : Fin n → ℝ) (hlimits : ∀ i, τmin i ≤ τmax i) :
    let q_s : Fin n → ℝ := deriv q s
    let q_ss : Fin n → ℝ := deriv (deriv q) s
    let A : Fin n → ℝ := M (q s) *ᵥ q_s
    let B : Fin n → ℝ := M (q s) *ᵥ (v ^ 2 • q_ss) + h (q s, v • q_s)
    let torque : ℝ → Fin n → ℝ := fun u =>
      M (q s) *ᵥ (u • q_s + v ^ 2 • q_ss) + h (q s, v • q_s)
    let actuator : Fin n → Set ℝ := fun i =>
      {u | τmin i ≤ torque u i ∧ torque u i ≤ τmax i}
    let feasible : Set ℝ := {u | ∀ i, τmin i ≤ torque u i ∧ torque u i ≤ τmax i}
    (∀ u : ℝ, torque u = u • A + B) ∧
    (∀ i : Fin n,
      (0 < A i → actuator i = Icc ((τmin i - B i) / A i) ((τmax i - B i) / A i)) ∧
      (A i < 0 → actuator i = Icc ((τmax i - B i) / A i) ((τmin i - B i) / A i)) ∧
      (A i = 0 →
        ((τmin i ≤ B i ∧ B i ≤ τmax i) → actuator i = univ) ∧
        (¬ (τmin i ≤ B i ∧ B i ≤ τmax i) → actuator i = ∅))) ∧
    feasible = (⋂ i : Fin n, actuator i) ∧
    (∀ u : ℝ, u ∈ feasible ↔ ∀ i : Fin n,
      τmin i ≤ A i * u + B i ∧ A i * u + B i ≤ τmax i)

end WantedExt.Physics
