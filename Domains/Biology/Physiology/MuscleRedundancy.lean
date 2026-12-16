/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Objective and constraint operators for muscle redundancy

For a Hill-type musculoskeletal model with $M$ muscles and $K$ joints on a time interval
$[t_0, t_f]$, `objectiveAndConstraintOperators` gives the objective of the muscle-redundancy
problem, the integral of the squared excitations plus the weighted squared ideal-actuator
inputs, together with its control bounds, torque balance, activation dynamics, Hill-model
relations and four alternative contraction-dynamics conditions, each by its formula.

## References

* [F. De Groote, A. L. Kinney, A. V. Rao and B. J. Fregly, *Evaluation of direct collocation
  optimal control problem formulations for solving the muscle redundancy problem*
  (Methods, "Musculoskeletal Model", (1)–(7) and Fig. 1; "Problem Formulations and Solution
  Method", (8)–(17))][degroote2016muscleredundancy]
-/

@[expose] public section

namespace WantedExt.Biology.MuscleRedundancyWanted

open Set MeasureTheory
open scoped BigOperators Interval

/-- Data for `M > 0` muscles and `K > 0` joints on a time interval `t₀ < tf`:
inverse-dynamics torques `T_IDk(t)`, moment arms `d_mk(t)`, an ideal-actuator
strength `T_max`, a weight `w > 0`, an activation law, per-muscle force curves
`f_t`, `f_act`, `f_v`, `f_pas`, contraction laws `f_1, …, f_4`, muscle–tendon
lengths `l_MT(t)`, and for each muscle positive `l_T^s`, `l_M^0`, `v_M^max` and
`F_M^0` plus an angle `α_0`, with a force-rate scale `s_F > 0`.
The activation law takes excitation followed by activation; contraction laws take
activation followed by their normalized state and, when implicit, their extra control.
Muscle and time arguments allow the laws to include prescribed geometry and scaling. -/
structure ProblemData (M K : ℕ) where
  /-- The initial time `t₀`. -/
  t₀ : ℝ
  /-- The final time `tf`. -/
  tf : ℝ
  time_lt : t₀ < tf
  muscles_pos : 0 < M
  joints_pos : 0 < K
  /-- The inverse-dynamics torque `T_IDk(t)` of joint `k` at time `t`. -/
  inverseTorque : Fin K → ℝ → ℝ
  /-- The moment arm `d_mk(t)` of muscle `m` about joint `k` at time `t`. -/
  momentArm : Fin M → Fin K → ℝ → ℝ
  /-- The ideal-actuator strength `T_max`. -/
  actuatorStrength : ℝ
  /-- The weight `w` of the ideal-actuator term of the objective. -/
  weight : ℝ
  weight_pos : 0 < weight
  /-- The activation law of muscle `m` at time `t`, a function of excitation and then activation. -/
  activationLaw : Fin M → ℝ → ℝ → ℝ → ℝ
  /-- The tendon force-length curve `f_t` of muscle `m`. -/
  tendonCurve : Fin M → ℝ → ℝ
  /-- The active muscle force-length curve `f_act` of muscle `m`. -/
  activeCurve : Fin M → ℝ → ℝ
  /-- The muscle force-velocity curve `f_v` of muscle `m`. -/
  velocityCurve : Fin M → ℝ → ℝ
  /-- The passive muscle force-length curve `f_pas` of muscle `m`. -/
  passiveCurve : Fin M → ℝ → ℝ
  /-- The explicit contraction law `f_1` of muscle `m` at time `t`, a function of activation and
  normalized tendon force. -/
  f₁ : Fin M → ℝ → ℝ → ℝ → ℝ
  /-- The explicit contraction law `f_2` of muscle `m` at time `t`, a function of activation and
  normalized fiber length. -/
  f₂ : Fin M → ℝ → ℝ → ℝ → ℝ
  /-- The implicit contraction law `f_3` of muscle `m` at time `t`, a function of activation,
  normalized tendon force and the extra control `u_F`. -/
  f₃ : Fin M → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- The implicit contraction law `f_4` of muscle `m` at time `t`, a function of activation,
  normalized fiber length and the extra control `u_v`. -/
  f₄ : Fin M → ℝ → ℝ → ℝ → ℝ → ℝ
  /-- The muscle-tendon length `l_MT(t)` of muscle `m` at time `t`. -/
  muscleTendonLength : Fin M → ℝ → ℝ
  /-- The tendon slack length `l_T^s` of muscle `m`. -/
  tendonSlackLength : Fin M → ℝ
  /-- The optimal fiber length `l_M^0` of muscle `m`. -/
  optimalFiberLength : Fin M → ℝ
  /-- The maximal fiber velocity `v_M^max` of muscle `m`. -/
  maxFiberVelocity : Fin M → ℝ
  /-- The peak isometric force `F_M^0` of muscle `m`. -/
  peakForce : Fin M → ℝ
  /-- The pennation angle `α_0` of muscle `m` at optimal fiber length. -/
  optimalPennation : Fin M → ℝ
  tendonSlackLength_pos : ∀ m, 0 < tendonSlackLength m
  optimalFiberLength_pos : ∀ m, 0 < optimalFiberLength m
  maxFiberVelocity_pos : ∀ m, 0 < maxFiberVelocity m
  peakForce_pos : ∀ m, 0 < peakForce m
  /-- The force-rate scale `s_F` of the implicit tendon-force formulation. -/
  forceRateScale : ℝ
  forceRateScale_pos : 0 < forceRateScale

/-- Functions on `[t₀, tf]`: for each muscle an excitation, activation, tendon force,
muscle force, tendon length, fiber length, pennation angle and the extra controls
`u_F`, `u_v`, and for each joint an actuator input; the excitations, actuator inputs,
`u_F` and `u_v` are continuous, and the activations, tendon forces and fiber lengths
differentiable, on `[t₀, tf]`. Bounds and dynamics are separate path operators.
The two extra controls are used by the implicit operators. Tendon length, muscle force
and pennation are algebraic Hill-model variables. -/
structure Trajectory {M K : ℕ} (p : ProblemData M K) where
  /-- The excitation of muscle `m` at time `t`. -/
  excitation : Fin M → ℝ → ℝ
  /-- The ideal-actuator input of joint `k` at time `t`. -/
  actuatorInput : Fin K → ℝ → ℝ
  /-- The activation of muscle `m` at time `t`. -/
  activation : Fin M → ℝ → ℝ
  /-- The tendon force of muscle `m` at time `t`. -/
  tendonForce : Fin M → ℝ → ℝ
  /-- The muscle force of muscle `m` at time `t`. -/
  muscleForce : Fin M → ℝ → ℝ
  /-- The tendon length of muscle `m` at time `t`. -/
  tendonLength : Fin M → ℝ → ℝ
  /-- The fiber length of muscle `m` at time `t`. -/
  fiberLength : Fin M → ℝ → ℝ
  /-- The pennation angle of muscle `m` at time `t`. -/
  pennation : Fin M → ℝ → ℝ
  /-- The extra control `u_F` of muscle `m`, used by the implicit tendon-force operator. -/
  uF : Fin M → ℝ → ℝ
  /-- The extra control `u_v` of muscle `m`, used by the implicit fiber-length operator. -/
  uv : Fin M → ℝ → ℝ
  excitation_continuous : ∀ m, ContinuousOn (excitation m) (Icc p.t₀ p.tf)
  actuatorInput_continuous : ∀ k, ContinuousOn (actuatorInput k) (Icc p.t₀ p.tf)
  uF_continuous : ∀ m, ContinuousOn (uF m) (Icc p.t₀ p.tf)
  uv_continuous : ∀ m, ContinuousOn (uv m) (Icc p.t₀ p.tf)
  activation_differentiable : ∀ m, DifferentiableOn ℝ (activation m) (Icc p.t₀ p.tf)
  tendonForce_differentiable : ∀ m, DifferentiableOn ℝ (tendonForce m) (Icc p.t₀ p.tf)
  fiberLength_differentiable : ∀ m, DifferentiableOn ℝ (fiberLength m) (Icc p.t₀ p.tf)

/-- Tendon length in units of tendon slack length. -/
noncomputable def Trajectory.normalizedTendonLength {M K : ℕ} {p : ProblemData M K}
    (x : Trajectory p) (m : Fin M) (t : ℝ) : ℝ :=
  x.tendonLength m t / p.tendonSlackLength m

/-- Fiber length in units of optimal fiber length. -/
noncomputable def Trajectory.normalizedFiberLength {M K : ℕ} {p : ProblemData M K}
    (x : Trajectory p) (m : Fin M) (t : ℝ) : ℝ :=
  x.fiberLength m t / p.optimalFiberLength m

/-- Fiber velocity is the derivative of fiber length within the time interval. -/
noncomputable def Trajectory.fiberVelocity {M K : ℕ} {p : ProblemData M K}
    (x : Trajectory p) (m : Fin M) (t : ℝ) : ℝ :=
  derivWithin (x.fiberLength m) (Icc p.t₀ p.tf) t

/-- Fiber velocity in units of maximal fiber velocity. -/
noncomputable def Trajectory.normalizedFiberVelocity {M K : ℕ} {p : ProblemData M K}
    (x : Trajectory p) (m : Fin M) (t : ℝ) : ℝ :=
  x.fiberVelocity m t / p.maxFiberVelocity m

/-- Tendon force in units of peak isometric muscle force. -/
noncomputable def Trajectory.normalizedTendonForce {M K : ℕ} {p : ProblemData M K}
    (x : Trajectory p) (m : Fin M) (t : ℝ) : ℝ :=
  x.tendonForce m t / p.peakForce m

/-- Squared muscle excitations and weighted squared ideal-actuator inputs. -/
def costDensity {M K : ℕ} {p : ProblemData M K} (x : Trajectory p) (t : ℝ) : ℝ :=
  (∑ m : Fin M, x.excitation m t ^ 2) +
    p.weight * ∑ k : Fin K, x.actuatorInput k t ^ 2

/-- A record of an objective (a real number for each trajectory) and eight path
predicates on trajectories: control bounds, torque balance, activation dynamics,
the Hill model, and four alternative contraction-dynamics conditions. -/
structure Operators {M K : ℕ} (p : ProblemData M K) where
  /-- The objective, a real number for each trajectory. -/
  objective : Trajectory p → ℝ
  /-- The bounds on excitations and ideal-actuator inputs. -/
  controlBounds : Trajectory p → Prop
  /-- Torque balance at every joint. -/
  torqueBalance : Trajectory p → Prop
  /-- The activation dynamics of every muscle. -/
  activationDynamics : Trajectory p → Prop
  /-- The Hill-model relations of every muscle. -/
  hillModel : Trajectory p → Prop
  /-- Contraction dynamics with normalized tendon force as the state. -/
  explicitForce : Trajectory p → Prop
  /-- Contraction dynamics with normalized fiber length as the state. -/
  explicitLength : Trajectory p → Prop
  /-- Implicit contraction dynamics with normalized tendon force as the state. -/
  implicitForce : Trajectory p → Prop
  /-- Implicit contraction dynamics with normalized fiber length as the state. -/
  implicitLength : Trajectory p → Prop

/-- Objective, torque-balance, activation and Hill-model path operators, together with
four alternative contraction-dynamics operators for the muscle-redundancy formulations.
Every operator is specified by its formula on a finite real interval with positive
muscle and joint counts, positive objective weight and positive normalization constants.
The supplied laws may depend on muscle and time; their explicit expressions are inputs.

The objective integrates squared excitation and weighted squared actuator input; its
integrand is interval-integrable under the control continuity assumptions. The Hill
relations use physical tendon force and fiber length normalized by the supplied muscle
parameters. Fiber velocity is the derivative of fiber length within the interval, and
the implicit length control is that velocity normalized by maximal fiber velocity.
Derivatives at both endpoints are taken within the closed interval. Activation,
tendon-force and fiber-length state trajectories are differentiable there, and all
controls, including the implicit controls, are continuous there.

The four contraction fields are alternatives, not simultaneous requirements. This
specifies only the displayed operators, not a full state-bounded feasible set, an
optimal solution, or equivalence or numerical comparisons between formulations.

Source: F. De Groote, A. L. Kinney, A. V. Rao and B. J. Fregly,
"Evaluation of direct collocation optimal control problem formulations for solving
the muscle redundancy problem", Annals of Biomedical Engineering 44 (2016),
2922–2936, https://doi.org/10.1007/s10439-016-1591-9. See "Muscle–Tendon Dynamics",
equations (1)–(7), Figure 1, and "Problem Formulations and Solution Method",
equations (8)–(17). Activation and force laws are supplied rather than specialized
to the source's particular curves. -/
public noncomputable def objectiveAndConstraintOperators {M K : ℕ} (p : ProblemData M K) :
    {o : Operators p //
      (∀ x : Trajectory p, o.objective x = ∫ t in p.t₀..p.tf, costDensity x t) ∧
      (∀ x : Trajectory p, IntervalIntegrable (costDensity x) volume p.t₀ p.tf) ∧
      (∀ x : Trajectory p, o.controlBounds x ↔
        (∀ m t, t ∈ Icc p.t₀ p.tf → 0 ≤ x.excitation m t ∧ x.excitation m t ≤ 1) ∧
        (∀ k t, t ∈ Icc p.t₀ p.tf →
          -1 ≤ x.actuatorInput k t ∧ x.actuatorInput k t ≤ 1)) ∧
      (∀ x : Trajectory p, o.torqueBalance x ↔ ∀ k t, t ∈ Icc p.t₀ p.tf →
        p.inverseTorque k t =
          (∑ m : Fin M, p.momentArm m k t * x.tendonForce m t) +
            x.actuatorInput k t * p.actuatorStrength) ∧
      (∀ x : Trajectory p, o.activationDynamics x ↔ ∀ m t, t ∈ Icc p.t₀ p.tf →
        HasDerivWithinAt (x.activation m)
          (p.activationLaw m t (x.excitation m t) (x.activation m t))
          (Icc p.t₀ p.tf) t) ∧
      (∀ x : Trajectory p, o.hillModel x ↔ ∀ m t, t ∈ Icc p.t₀ p.tf →
        x.tendonForce m t = p.peakForce m * p.tendonCurve m (x.normalizedTendonLength m t) ∧
        x.muscleForce m t = p.peakForce m *
          (x.activation m t * p.activeCurve m (x.normalizedFiberLength m t) *
            p.velocityCurve m (x.normalizedFiberVelocity m t) +
              p.passiveCurve m (x.normalizedFiberLength m t)) ∧
        p.muscleTendonLength m t =
          x.tendonLength m t + x.fiberLength m t * Real.cos (x.pennation m t) ∧
        x.fiberLength m t * Real.sin (x.pennation m t) =
          p.optimalFiberLength m * Real.sin (p.optimalPennation m) ∧
        x.tendonForce m t = x.muscleForce m t * Real.cos (x.pennation m t)) ∧
      (∀ x : Trajectory p, o.explicitForce x ↔ ∀ m t, t ∈ Icc p.t₀ p.tf →
        HasDerivWithinAt (x.normalizedTendonForce m)
          (p.f₁ m t (x.activation m t) (x.normalizedTendonForce m t))
          (Icc p.t₀ p.tf) t) ∧
      (∀ x : Trajectory p, o.explicitLength x ↔ ∀ m t, t ∈ Icc p.t₀ p.tf →
        HasDerivWithinAt (x.normalizedFiberLength m)
          (p.f₂ m t (x.activation m t) (x.normalizedFiberLength m t))
          (Icc p.t₀ p.tf) t) ∧
      (∀ x : Trajectory p, o.implicitForce x ↔ ∀ m t, t ∈ Icc p.t₀ p.tf →
        HasDerivWithinAt (x.normalizedTendonForce m) (p.forceRateScale * x.uF m t)
          (Icc p.t₀ p.tf) t ∧
        p.f₃ m t (x.activation m t) (x.normalizedTendonForce m t) (x.uF m t) = 0) ∧
      (∀ x : Trajectory p, o.implicitLength x ↔ ∀ m t, t ∈ Icc p.t₀ p.tf →
        x.uv m t = x.normalizedFiberVelocity m t ∧
        HasDerivWithinAt (x.normalizedFiberLength m)
          ((p.maxFiberVelocity m / p.optimalFiberLength m) * x.uv m t)
          (Icc p.t₀ p.tf) t ∧
        p.f₄ m t (x.activation m t) (x.normalizedFiberLength m t) (x.uv m t) = 0)} :=
  ⟨{ objective := fun x => ∫ t in p.t₀..p.tf, costDensity x t
     controlBounds := fun x =>
       (∀ m t, t ∈ Icc p.t₀ p.tf → 0 ≤ x.excitation m t ∧ x.excitation m t ≤ 1) ∧
         (∀ k t, t ∈ Icc p.t₀ p.tf → -1 ≤ x.actuatorInput k t ∧ x.actuatorInput k t ≤ 1)
     torqueBalance := fun x => ∀ k t, t ∈ Icc p.t₀ p.tf →
       p.inverseTorque k t =
         (∑ m : Fin M, p.momentArm m k t * x.tendonForce m t) +
           x.actuatorInput k t * p.actuatorStrength
     activationDynamics := fun x => ∀ m t, t ∈ Icc p.t₀ p.tf →
       HasDerivWithinAt (x.activation m)
         (p.activationLaw m t (x.excitation m t) (x.activation m t)) (Icc p.t₀ p.tf) t
     hillModel := fun x => ∀ m t, t ∈ Icc p.t₀ p.tf →
       x.tendonForce m t = p.peakForce m * p.tendonCurve m (x.normalizedTendonLength m t) ∧
       x.muscleForce m t = p.peakForce m *
         (x.activation m t * p.activeCurve m (x.normalizedFiberLength m t) *
           p.velocityCurve m (x.normalizedFiberVelocity m t) +
             p.passiveCurve m (x.normalizedFiberLength m t)) ∧
       p.muscleTendonLength m t =
         x.tendonLength m t + x.fiberLength m t * Real.cos (x.pennation m t) ∧
       x.fiberLength m t * Real.sin (x.pennation m t) =
         p.optimalFiberLength m * Real.sin (p.optimalPennation m) ∧
       x.tendonForce m t = x.muscleForce m t * Real.cos (x.pennation m t)
     explicitForce := fun x => ∀ m t, t ∈ Icc p.t₀ p.tf →
       HasDerivWithinAt (x.normalizedTendonForce m)
         (p.f₁ m t (x.activation m t) (x.normalizedTendonForce m t)) (Icc p.t₀ p.tf) t
     explicitLength := fun x => ∀ m t, t ∈ Icc p.t₀ p.tf →
       HasDerivWithinAt (x.normalizedFiberLength m)
         (p.f₂ m t (x.activation m t) (x.normalizedFiberLength m t)) (Icc p.t₀ p.tf) t
     implicitForce := fun x => ∀ m t, t ∈ Icc p.t₀ p.tf →
       HasDerivWithinAt (x.normalizedTendonForce m) (p.forceRateScale * x.uF m t)
         (Icc p.t₀ p.tf) t ∧
       p.f₃ m t (x.activation m t) (x.normalizedTendonForce m t) (x.uF m t) = 0
     implicitLength := fun x => ∀ m t, t ∈ Icc p.t₀ p.tf →
       x.uv m t = x.normalizedFiberVelocity m t ∧
       HasDerivWithinAt (x.normalizedFiberLength m)
         ((p.maxFiberVelocity m / p.optimalFiberLength m) * x.uv m t) (Icc p.t₀ p.tf) t ∧
       p.f₄ m t (x.activation m t) (x.normalizedFiberLength m t) (x.uv m t) = 0 },
    fun _ => rfl,
    fun x => by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le p.time_lt.le]
      exact (continuousOn_finsetSum _ fun m _ => (x.excitation_continuous m).pow 2).add
        (continuousOn_const.mul
          (continuousOn_finsetSum _ fun k _ => (x.actuatorInput_continuous k).pow 2)),
    fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ => Iff.rfl⟩

end WantedExt.Biology.MuscleRedundancyWanted
