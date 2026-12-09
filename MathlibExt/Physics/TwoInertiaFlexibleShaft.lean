/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

public section

/-!
# Two-inertia flexible-shaft model of the stage

## Main results

`MathlibExt.Physics.two_inertia_flexible_shaft_state_space` derives the four-coordinate
state-space equation from the Kelvin–Voigt shaft law and rotor balances. It retains the
positive inertias and stiffness, nonnegative damping, piecewise-continuous inputs with locally
finite breakpoints and one-sided limits, C¹ angles, continuous speeds, and speed differentiability
off the breakpoints. The proof assembles coordinate derivatives within the half-line and
rearranges the balances; at zero the derivative remains right-sided.

## Reference

G. Shahgholian, "Modeling and Simulation of a Two-Mass Resonant System with Speed Controller",
International Journal of Information and Electronics Engineering 3 (2013), §II
(https://ijiee.org/index.php/ijiee/article/download/723/705/1427), for the motor, load and shaft
dynamics. Here both frame-referenced viscous losses are set to zero and the internal shaft damper is
retained. The source does not prove the four-coordinate state-space implication under the half-line
regularity and breakpoint assumptions used here.
-/

open Set Matrix Filter Topology

namespace MathlibExt.Physics

/-- **State-space form of the two-inertia flexible-shaft model.** Assume the following model of the
benchtop stage: the motor and the load are
two rigid rotors of inertias `Jm > 0` and `Jl > 0`, joined by a massless shaft with torsional
stiffness `k > 0` and internal torsional damping `c ≥ 0`, at unit gear ratio, with both angles
`θm t` (motor) and `θl t` (load) measured in one physical shaft coordinate, positive in the
same rotational direction. Speeds are `ωm = θm'` and `ωl = θl'`, the shaft twist is
`φ = θm - θl`, `Tm` is the prescribed motor input torque, `TL` the opposing external load
torque, and `Ts` the internal shaft torque, positive on the load rotor and reacting back on
the motor rotor. The inputs `Tm, TL` are piecewise continuous on `[0, ∞)`: they are continuous
off a common breakpoint set `s`, which is finite in every bounded nonnegative time interval,
and have finite right limits at its nonnegative points and finite left limits at its positive
points. Angles are C¹ and speeds are continuous on the half-line, including across input jumps;
speeds need only be differentiable off `s`. All derivatives are within the half-line and at
zero are right-sided; left input limits are taken within `[0, t)` only for `t > 0`.
The shaft constitutive law (Kelvin–Voigt) is
`Ts = k * (θm - θl) + c * (ωm - ωl)`, and the rotor balances, read between input
discontinuities, are `Jm * ωm' = Tm - Ts` and `Jl * ωl' = Ts - TL`. With state
`x = (θm, ωm, θl, ωl)` and input `u = (Tm, TL)`, the model takes the state-space form
`x' = A *ᵥ x + B *ᵥ u` off `s`, where the rows of A are (0, 1, 0, 0), (−k/Jm, −c/Jm, k/Jm, c/Jm),
(0, 0, 0, 1) and (k/Jl, c/Jl, −k/Jl, −c/Jl), and the rows of B are (0, 0), (1/Jm, 0), (0, 0) and
(0, −1/Jl). The case `c = 0` is the undamped two-inertia model.

Source: G. Shahgholian, "Modeling and Simulation of a Two-Mass Resonant System with Speed
Controller", International Journal of Information and Electronics Engineering 3 (2013), §II
(https://ijiee.org/index.php/ijiee/article/download/723/705/1427), for the motor, load and shaft
dynamics. Here both frame-referenced viscous losses are set to zero and the internal shaft damper is
retained. The source does not prove the four-coordinate state-space implication under the half-line
regularity and breakpoint assumptions used here. -/
public theorem two_inertia_flexible_shaft_state_space
    {Jm Jl k c : ℝ} (hJm : 0 < Jm) (hJl : 0 < Jl) (hk : 0 < k) (hc : 0 ≤ c)
    (Tm TL : ℝ → ℝ) (s : Set ℝ)
    (hs : ∀ T : ℝ, 0 ≤ T → (s ∩ Icc 0 T).Finite)
    (hTm : ContinuousOn Tm (Ici 0 \ s)) (hTL : ContinuousOn TL (Ici 0 \ s))
    (hTm_right : ∀ t ∈ s ∩ Ici (0 : ℝ), ∃ L : ℝ, Tendsto Tm (𝓝[>] t) (𝓝 L))
    (hTL_right : ∀ t ∈ s ∩ Ici (0 : ℝ), ∃ L : ℝ, Tendsto TL (𝓝[>] t) (𝓝 L))
    (hTm_left : ∀ t ∈ s ∩ Ioi (0 : ℝ), ∃ L : ℝ, Tendsto Tm (𝓝[Ico 0 t] t) (𝓝 L))
    (hTL_left : ∀ t ∈ s ∩ Ioi (0 : ℝ), ∃ L : ℝ, Tendsto TL (𝓝[Ico 0 t] t) (𝓝 L))
    (θm ωm θl ωl Ts : ℝ → ℝ)
    (hθm : ContDiffOn ℝ 1 θm (Ici 0)) (hθl : ContDiffOn ℝ 1 θl (Ici 0))
    (hωm : ContinuousOn ωm (Ici 0)) (hωl : ContinuousOn ωl (Ici 0))
    (hωm_diff : ∀ t ∈ Ici (0 : ℝ) \ s, DifferentiableWithinAt ℝ ωm (Ici 0) t)
    (hωl_diff : ∀ t ∈ Ici (0 : ℝ) \ s, DifferentiableWithinAt ℝ ωl (Ici 0) t)
    (hωm_eq : ∀ t ∈ Ici (0 : ℝ), ωm t = derivWithin θm (Ici 0) t)
    (hωl_eq : ∀ t ∈ Ici (0 : ℝ), ωl t = derivWithin θl (Ici 0) t)
    (hTs : ∀ t ∈ Ici (0 : ℝ),
      Ts t = k * (θm t - θl t) + c * (ωm t - ωl t))
    (hmotor : ∀ t ∈ Ici (0 : ℝ) \ s, Jm * derivWithin ωm (Ici 0) t = Tm t - Ts t)
    (hload : ∀ t ∈ Ici (0 : ℝ) \ s, Jl * derivWithin ωl (Ici 0) t = Ts t - TL t) :
    let x : ℝ → Fin 4 → ℝ := fun t => ![θm t, ωm t, θl t, ωl t]
    let u : ℝ → Fin 2 → ℝ := fun t => ![Tm t, TL t]
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 1, 0, 0; -k / Jm, -c / Jm, k / Jm, c / Jm;
        0, 0, 0, 1; k / Jl, c / Jl, -k / Jl, -c / Jl]
    let B : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; 1 / Jm, 0; 0, 0; 0, -1 / Jl]
    ∀ t ∈ Ici (0 : ℝ) \ s, derivWithin x (Ici 0) t = (A *ᵥ x t) + (B *ᵥ u t)
    := by
  have _ := hk
  have _ := hc
  have _ := hs
  have _ := hTm
  have _ := hTL
  have _ := hTm_right
  have _ := hTL_right
  have _ := hTm_left
  have _ := hTL_left
  have _ := hωm
  have _ := hωl
  dsimp only
  intro t ht
  have hd : ∀ i : Fin 4, DifferentiableWithinAt ℝ
      (fun r => ![θm r, ωm r, θl r, ωl r] i) (Ici 0) t := by
    intro i
    fin_cases i
    · simpa using hθm.differentiableOn_one t ht.1
    · simpa using hωm_diff t ht
    · simpa using hθl.differentiableOn_one t ht.1
    · simpa using hωl_diff t ht
  rw [derivWithin_pi hd]
  ext i
  fin_cases i <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      Fin.reduceFinMk, cons_val_zero, cons_val, mulVec_cons, mulVec_empty, add_zero,
      one_div, Pi.add_apply, Pi.smul_apply, Function.comp_apply, head_cons,
      smul_eq_mul, mul_zero, tail_cons, mul_one, zero_add]
  · exact (hωm_eq t ht.1).symm
  · have hm := hmotor t ht
    rw [hTs t ht.1] at hm
    field_simp [ne_of_gt hJm]
    nlinarith [hm]
  · exact (hωl_eq t ht.1).symm
  · have hl := hload t ht
    rw [hTs t ht.1] at hl
    field_simp [ne_of_gt hJl]
    nlinarith [hl]

end MathlibExt.Physics
