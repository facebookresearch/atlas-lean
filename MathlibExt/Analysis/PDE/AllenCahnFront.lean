/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A planar Allen–Cahn front and its radial residual

The sigmoid solves the unbalanced cubic traveling-wave equation exactly. In radial coordinates,
the additional curvature term changes the stationary residual by the radial curvature.
-/

@[expose] public section

namespace AllenCahn

noncomputable section

/-- For real `ε`, `ν`, and `v`, the scaled cubic reaction is
`v (1 - v) (2 v - (1 - ν ε)) / ε²`; real division gives zero at `ε = 0`.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §1.1, equation (ACε). -/
def reaction (ε ν v : ℝ) : ℝ := v * (1 - v) * (2 * v - (1 - ν * ε)) / ε ^ 2

/-- For real width parameter `ε`, front location `a`, and coordinate `s`, the decreasing profile
is `sigmoid ((a - s) / ε)` when `ε > 0`. At `ε = 0` real division gives the constant `1/2`.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §1.1, equation (2), in sigmoid form
with diffusion coefficient one and selection coefficient `ε⁻²`. -/
def front (ε a s : ℝ) : ℝ := Real.sigmoid ((a - s) / ε)

private theorem front_hasDerivAt (ε a s : ℝ) :
    HasDerivAt (front ε a) (-(front ε a s * (1 - front ε a s)) / ε) s := by
  have h : HasDerivAt (fun y : ℝ => (a - y) / ε) ((0 - 1) / ε) s :=
    ((hasDerivAt_const s a).sub (hasDerivAt_id' s)).div_const ε
  apply ((Real.hasDerivAt_sigmoid ((a - s) / ε)).comp s h).congr_deriv
  unfold front
  ring

private theorem front_deriv (ε a : ℝ) :
    deriv (front ε a) = fun s => -(front ε a s * (1 - front ε a s)) / ε :=
  funext fun s => (front_hasDerivAt ε a s).deriv

/-- For all real `a`, `ν`, `κ`, `s` and nonzero real `ε`, put `U(s) = sigmoid ((a - s) / ε)`.
Then `U'' + κ U' + reaction(ε,ν,U) = (ν - κ) U (1 - U) / ε`. In particular, inserting
`κ = (d - 1) / s` gives the stationary radial residual at radius `s > 0` in dimension `d`.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §1.1, (ACε), (2) and the force
balance before Theorem 1.6. The residual identity is derived here. -/
theorem front_residual {ε : ℝ} (hε : ε ≠ 0) (a ν κ s : ℝ) :
    deriv (deriv (front ε a)) s + κ * deriv (front ε a) s + reaction ε ν (front ε a s) =
      (ν - κ) * front ε a s * (1 - front ε a s) / ε := by
  have h := front_hasDerivAt ε a s
  have hh := ((h.mul ((hasDerivAt_const s (1 : ℝ)).sub h)).neg.div_const ε).deriv
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply] at hh
  rw [front_deriv, hh]
  unfold reaction
  field_simp <;> ring

/-- For nonzero `ε` and real speed `ν`, `u(t,s) = sigmoid ((ν t - s) / ε)` satisfies
`∂ₜu = ∂ₛₛu + reaction(ε,ν,u)` at every `t,s`. This is the decreasing planar wave;
reflection in the spatial coordinate gives the increasing orientation.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §1.1, equation (2), specialized
to the scaling of (ACε). -/
theorem traveling_front {ε : ℝ} (hε : ε ≠ 0) (ν t s : ℝ) :
    HasDerivAt (fun τ => front ε (ν * τ) s)
      (deriv (deriv (front ε (ν * t))) s + reaction ε ν (front ε (ν * t) s)) t := by
  have he := front_residual hε (ν * t) ν 0 s
  simp only [zero_mul, add_zero, sub_zero] at he
  rw [he]
  have h := (((hasDerivAt_const_mul ν (x := t)).sub (hasDerivAt_const t s)).div_const ε)
  apply ((Real.hasDerivAt_sigmoid ((ν * t - s) / ε)).comp t h).congr_deriv
  unfold front
  simp only [Pi.sub_apply, sub_zero]
  ring

/-- For positive width `ε` and real `a, ν, κ, s`, the stationary residual of
`U(s) = sigmoid ((a - s) / ε)` is nonpositive exactly when `ν ≤ κ`.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §1.1, discussion before Theorem 1.6;
derived here from the exact front and its residual. -/
theorem front_residual_nonpos_iff {ε : ℝ} (hε : 0 < ε) (a ν κ s : ℝ) :
    deriv (deriv (front ε a)) s + κ * deriv (front ε a) s + reaction ε ν (front ε a s) ≤ 0 ↔
      ν ≤ κ := by
  have hp : 0 < front ε a s * (1 - front ε a s) :=
    mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))
  rw [front_residual hε.ne', div_le_iff₀ hε, zero_mul, mul_assoc,
    ← zero_mul (front ε a s * (1 - front ε a s)), mul_le_mul_iff_left₀ hp, sub_nonpos]

end

end AllenCahn
