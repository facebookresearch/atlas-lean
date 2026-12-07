/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Circuits.DCMotorEnergyBridge
public import PhyslibExt.Mechanics.MachineElements

@[expose] public section

namespace Physics.BenchtopPositioningStage

open Mechanics.MachineElements
open PhyslibExt.Circuits.DCMotorEnergyBridge

/-- An ideal constant-field DC motor, rigid lossless gear train, rotary load, and motor-shaft
incremental encoder. Angles and speeds are signed about the common shaft-axis direction;
`loadTorque` is an opposing torque, so the load absorbs `loadTorque * speed`.
The shared motor constant uses coherent SI units. Encoder resolution counts decoded increments
per revolution, with an unspecified phase offset and an ideal quantization error of at most
half a decoded count, as in Merry et al. §2.
The encoder hypothesis assumes no missed counts; it specifies no floor or rounding convention. -/
structure Model where
  meshCount : ℕ
  meshCount_pos : 0 < meshCount
  gears : Fin meshCount → Mesh
  resistance : ℝ
  inductance : ℝ
  motorConstant : ℝ
  motorInertia : ℝ
  loadInertia : ℝ
  motorDamping : ℝ
  loadDamping : ℝ
  resistance_pos : 0 < resistance
  inductance_pos : 0 < inductance
  motorConstant_pos : 0 < motorConstant
  motorInertia_pos : 0 < motorInertia
  loadInertia_pos : 0 < loadInertia
  motorDamping_nonneg : 0 ≤ motorDamping
  loadDamping_nonneg : 0 ≤ loadDamping
  referenceTime : ℝ
  angle : Fin (meshCount + 1) → ℝ → ℝ
  speed : Fin (meshCount + 1) → ℝ → ℝ
  voltage : ℝ → ℝ
  current : ℝ → ℝ
  backEMF : ℝ → ℝ
  electromagneticTorque : ℝ → ℝ
  inputTorque : ℝ → ℝ
  deliveredTorque : ℝ → ℝ
  loadTorque : ℝ → ℝ
  upstreamTorque : ℝ → Fin meshCount → ℝ
  downstreamTorque : ℝ → Fin meshCount → ℝ
  angle_derivative : ∀ j t, HasDerivAt (angle j) (speed j t) t
  speed_differentiable : ∀ j t, DifferentiableAt ℝ (speed j) t
  current_differentiable : ∀ t, DifferentiableAt ℝ current t
  no_slip : ∀ t, IsNoSlip gears (fun j => speed j t)
  rigid_angle : ∀ t,
    angle (Fin.last meshCount) t - angle (Fin.last meshCount) referenceTime =
      trainRatio gears * (angle 0 t - angle 0 referenceTime)
  lossless : ∀ t, IsLossless gears (upstreamTorque t) (downstreamTorque t)
  intermediate_equilibrium : ∀ t j, j ≠ 0 → j ≠ Fin.last meshCount →
    shaftLoad (upstreamTorque t) (downstreamTorque t) j = 0
  input_torque : ∀ t,
    inputTorque t = shaftLoad (upstreamTorque t) (downstreamTorque t) 0
  delivered_torque : ∀ t,
    deliveredTorque t = -shaftLoad (upstreamTorque t) (downstreamTorque t)
      (Fin.last meshCount)
  electromagnetic_torque : ∀ t, electromagneticTorque t = motorConstant * current t
  back_emf : ∀ t, backEMF t = motorConstant * speed 0 t
  armature_inductor : ∀ t,
    (Matrix.mulVec (Matrix.transpose motorIncidence)
      (motorPotentials (voltage t) resistance (current t) motorConstant (speed 0 t))) 2 =
        inductance * deriv current t
  motor_balance : ∀ t,
    motorInertia * deriv (speed 0) t =
      electromagneticTorque t - motorDamping * speed 0 t - inputTorque t
  load_balance : ∀ t,
    loadInertia * deriv (speed (Fin.last meshCount)) t =
      deliveredTorque t - loadDamping * speed (Fin.last meshCount) t - loadTorque t
  encoderResolution : ℕ+
  encoderCount : ℝ → ℤ
  encoderOffset : ℝ
  encoder_quantization : ∀ t,
    |angle 0 t - (encoderOffset +
      (2 * Real.pi / (encoderResolution : ℝ)) * (encoderCount t : ℝ))| ≤
        Real.pi / (encoderResolution : ℝ)

/-- Relative motor angle reported by the incremental encoder, in radians. -/
noncomputable def Model.encoderDisplacement (stage : Model) (t : ℝ) : ℝ :=
  (2 * Real.pi / (stage.encoderResolution : ℝ)) *
    ((stage.encoderCount t - stage.encoderCount stage.referenceTime : ℤ) : ℝ)

/-- The armature equation obtained from the existing motor-loop inductance law. -/
theorem Model.armature_equation (stage : Model) (t : ℝ) :
    stage.voltage t = stage.resistance * stage.current t +
      stage.inductance * deriv stage.current t + stage.motorConstant * stage.speed 0 t :=
  (motor_inductor_law_iff (stage.voltage t) stage.resistance stage.inductance
    (stage.current t) (deriv stage.current t) stage.motorConstant (stage.speed 0 t)).mp
      (stage.armature_inductor t)

/-- Wanted data for the benchtop positioning stage: a rotary load driven by a constant-field
DC motor through a rigid, lossless, constant-ratio gear train, with an incremental motor-shaft
encoder, using `Model`'s variables, torque signs, and armature law.

Sources: Lynch and Park, *Modern Robotics* (2017), §8.9, Actuation, Gearing, and Friction;
Messner and Tilbury, *DC Motor Speed: System Modeling*, equations (3)–(7),
https://ctms.engin.umich.edu/CTMS/index.php?example=MotorSpeed&section=SystemModeling;
Merry, van de Molengraft and Steinbuch, *Velocity and Acceleration Estimation for Optical
Incremental Encoders* (2008), §2,
https://folk.ntnu.no/skoge/prost/proceedings/ifac2008/data/papers/2571.pdf.

The model uses positive resistance, inductance, inertias, and motor constant, nonnegative
viscous damping, coherent SI reciprocity, and an ideal encoder with no missed decoded counts
and quantization error of at most half a decoded count, as in Merry et al. §2.
Its offset is unspecified; only count differences report displacement from the reference time. -/
def_wanted benchtopPositioningStage : Model

end Physics.BenchtopPositioningStage
