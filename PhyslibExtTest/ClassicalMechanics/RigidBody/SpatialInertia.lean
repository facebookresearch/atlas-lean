/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.ClassicalMechanics.RigidBody.SpatialInertia
import Mathlib.Algebra.Order.Star.Real
import PhyslibExt.Mechanics.RigidMotionPorts

/-!
# Tests of spatial inertia and rigid-body kinetic energy

`PhyslibExtTest.ClassicalMechanics.RigidBody.SpatialInertia.body` has six unit point masses at the
opposite points on the three axes with radii `1`, `2`, and `3`.
`PhyslibExtTest.ClassicalMechanics.RigidBody.SpatialInertia.body_data` checks mass `6`, centre of
mass `0`, and inertia `diag(26, 20, 10)`.
`PhyslibExtTest.ClassicalMechanics.RigidBody.SpatialInertia.motion` translates with inertial
velocity `(1, 2, 3)` and has a constant quarter-turn orientation.
`PhyslibExtTest.ClassicalMechanics.RigidBody.SpatialInertia.motion_hypotheses` checks positive mass
and positive-definite inertia; `PhyslibExtTest.ClassicalMechanics.RigidBody.SpatialInertia.G` is its
spatial inertia.
`PhyslibExtTest.ClassicalMechanics.RigidBody.SpatialInertia.trajectory_differentiable` and
`PhyslibExtTest.ClassicalMechanics.RigidBody.SpatialInertia.motion_velocity` check the trajectory
and its velocity.

## Main results

Examples use `WantedExt.Physics.spatialInertia_kineticEnergy` to check symmetry, positive
definiteness, angular-first momentum and energy with both components nonzero, positivity when
only one component is nonzero, and the translating motion's kinetic energy `42`. A rotating
motion has nonzero angular velocity and kinetic energy `5`.
The private theorem `kineticEnergy_pos_of_nonzero_twist` derives strict positivity of kinetic
energy from a nonzero physical twist.

## References

K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge
University Press, 2017, Section 8.2.2, Eqs. (8.32)–(8.34), <https://doi.org/10.1017/9781316661239>;
R. M. Murray, Z. Li and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC
Press, 1994, Chapter 4, Section 4.2.2, pp. 160–164, <https://doi.org/10.1201/9781315136370>.
-/

public section

open scoped Matrix
open Units.EngineeringFrames Mechanics.RigidMotionPorts

namespace PhyslibExtTest.ClassicalMechanics.RigidBody.SpatialInertia

private noncomputable def body : RigidBody 3 where
  ρ :=
    { toFun := fun f => f ⟨![1, 0, 0]⟩ + f ⟨![-1, 0, 0]⟩ + f ⟨![0, 2, 0]⟩ +
        f ⟨![0, -2, 0]⟩ + f ⟨![0, 0, 3]⟩ + f ⟨![0, 0, -3]⟩
      map_add' := fun f g => by
        simp only [ContMDiffMap.coe_add, Pi.add_apply]
        ring
      map_smul' := fun r f => by
        simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

private lemma body_data : body.mass = 6 ∧ body.centerOfMass = 0 ∧
    body.inertiaTensorAbout body.centerOfMass = Matrix.diagonal ![26, 20, 10] := by
  have hc : body.centerOfMass = 0 := by
    ext i
    fin_cases i <;> simp [RigidBody.centerOfMass, body]
  refine ⟨by norm_num [RigidBody.mass, body], hc, ?_⟩
  rw [hc, RigidBody.inertiaTensorAbout_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [RigidBody.inertiaTensor, body, Fin.sum_univ_three]

private noncomputable def motion : RigidBodyMotion 3 where
  toRigidBody := body
  comTrajectory := fun t => ⟨![t.val, 2 * t.val, 3 * t.val]⟩
  orientation := fun _ => quarterTurnZ

private lemma motion_hypotheses : 0 < motion.mass ∧ motion.centerOfMass = 0 ∧
    (motion.inertiaTensorAbout motion.centerOfMass).PosDef := by
  refine ⟨?_, body_data.2.1, ?_⟩
  · change 0 < body.mass
    rw [body_data.1]
    norm_num
  · change (body.inertiaTensorAbout body.centerOfMass).PosDef
    rw [body_data.2.2]
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> norm_num

private abbrev G : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal ![26, 20, 10]) 0 0 ((6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

example : Gᵀ = G ∧ G.PosDef := by
  have h := WantedExt.Physics.spatialInertia_kineticEnergy motion motion_hypotheses.1
    motion_hypotheses.2.1 motion_hypotheses.2.2
  simpa only [motion, body_data.1, body_data.2.2] using And.intro h.1 h.2.1

example :
    G *ᵥ Sum.elim ![1, 2, 3] ![2, -1, 3] = Sum.elim ![26, 40, 30] ![12, -6, 18] ∧
      1 / 2 * (Sum.elim ![1, 2, 3] ![2, -1, 3] ⬝ᵥ
        (G *ᵥ Sum.elim ![1, 2, 3] ![2, -1, 3])) = 140 := by
  have h := (WantedExt.Physics.spatialInertia_kineticEnergy motion motion_hypotheses.1
    motion_hypotheses.2.1 motion_hypotheses.2.2).2.2.1 ![1, 2, 3] ![2, -1, 3]
  dsimp only at h
  simp only [motion, body_data.1, body_data.2.2] at h
  constructor
  · refine h.1.trans ?_
    congr 1 <;> ext i <;> fin_cases i <;>
      norm_num [Matrix.mulVec_diagonal]
  · calc
      _ = 1 / 2 * (![1, 2, 3] ⬝ᵥ (Matrix.diagonal ![26, 20, 10] *ᵥ ![1, 2, 3])) +
          1 / 2 * 6 * (![2, -1, 3] ⬝ᵥ ![2, -1, 3]) := h.2.symm
      _ = 140 := by norm_num [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]

example :
    0 < Sum.elim (0 : Fin 3 → ℝ) ![2, -1, 3] ⬝ᵥ
      (G *ᵥ Sum.elim (0 : Fin 3 → ℝ) ![2, -1, 3]) ∧
    0 < Sum.elim ![1, 2, 3] (0 : Fin 3 → ℝ) ⬝ᵥ
      (G *ᵥ Sum.elim ![1, 2, 3] (0 : Fin 3 → ℝ)) := by
  have h := (WantedExt.Physics.spatialInertia_kineticEnergy motion motion_hypotheses.1
    motion_hypotheses.2.1 motion_hypotheses.2.2).2.1
  have hG : G.PosDef := by
    simpa only [motion, body_data.1, body_data.2.2] using h
  constructor
  · have hn : Sum.elim (0 : Fin 3 → ℝ) ![2, -1, 3] ≠ 0 := by
      intro he
      have := congrFun he (Sum.inr 0)
      norm_num at this
    simpa using hG.dotProduct_mulVec_pos hn
  · have hn : Sum.elim ![1, 2, 3] (0 : Fin 3 → ℝ) ≠ 0 := by
      intro he
      have := congrFun he (Sum.inl 0)
      norm_num at this
    simpa using hG.dotProduct_mulVec_pos hn

private lemma trajectory_differentiable : Differentiable ℝ motion.comTrajectory := by
  refine Space.mk_differentiable.comp (differentiable_pi.mpr fun i => ?_)
  fin_cases i
  · exact Time.toRealCLM.differentiable
  · exact differentiable_const _ |>.mul Time.toRealCLM.differentiable
  · exact differentiable_const _ |>.mul Time.toRealCLM.differentiable

private lemma motion_velocity (t : Time) :
    (motion.centerOfMassVelocity t : Fin 3 → ℝ) = ![1, 2, 3] := by
  funext i
  rw [RigidBodyMotion.centerOfMassVelocity_eq, Time.derivVec_space trajectory_differentiable t i]
  fin_cases i
  · exact Time.deriv_eq_of_hasDerivAt (hasDerivAt_id _)
  · have hd : HasDerivAt (fun x : ℝ => 2 * x) 2 t.val := by
      simpa using (hasDerivAt_id t.val).const_mul (2 : ℝ)
    exact Time.deriv_eq_of_hasDerivAt hd
  · have hd : HasDerivAt (fun x : ℝ => 3 * x) 3 t.val := by
      simpa using (hasDerivAt_id t.val).const_mul (3 : ℝ)
    exact Time.deriv_eq_of_hasDerivAt hd

example (t : Time) :
    inertialToBodyVec (motion.orientation t) (motion.centerOfMassVelocity t : Fin 3 → ℝ) =
      ![2, -1, 3] ∧ motion.kineticEnergy t = 42 ∧
      motion.kineticEnergy t = 1 / 2 *
        (Sum.elim (0 : Fin 3 → ℝ) ![2, -1, 3] ⬝ᵥ
          (G *ᵥ Sum.elim (0 : Fin 3 → ℝ) ![2, -1, 3])) := by
  have hv : inertialToBodyVec (motion.orientation t)
      (motion.centerOfMassVelocity t : Fin 3 → ℝ) = ![2, -1, 3] := by
    rw [motion_velocity]
    change inertialToBodyVec quarterTurnZ ![1, 2, 3] = ![2, -1, 3]
    ext i
    fin_cases i <;>
      norm_num [inertialToBodyVec, quarterTurnZ, rotZ_degToRad_ninety, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
  have hω : motion.bodyAngularVelocity t = 0 := congrFun
    (RigidBodyMotion.bodyAngularVelocity_of_orientation_const motion quarterTurnZ rfl) t
  have h := (WantedExt.Physics.spatialInertia_kineticEnergy motion motion_hypotheses.1
    motion_hypotheses.2.1 motion_hypotheses.2.2).2.2.2 t (differentiableAt_const _)
      (trajectory_differentiable t)
  dsimp only at h
  rw [hω, hv] at h
  simp only [motion, body_data.1, body_data.2.2] at h
  refine ⟨hv, ?_, h.2⟩
  exact h.1.trans (by norm_num [dotProduct, Fin.sum_univ_three])

example (t : Time) : (fixedAxisMotion body 1 0).kineticEnergy t = 5 := by
  have hR : DifferentiableAt ℝ
      (fun s => ((fixedAxisMotion body 1 0).orientation s).1) t := by
    exact differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      ((contDiff_fixedAxisMotion_orientation_apply body 1 0 i j).differentiable (by simp)) t
  have hω := fixedAxisMotion_bodyAngularVelocity body 1 0 t
  rw [(deriv_fixedAxisAngle 1 0 t).1] at hω
  simp only [zero_mul, add_zero] at hω
  have hm : 0 < (fixedAxisMotion body 1 0).mass := by
    change 0 < body.mass
    rw [body_data.1]
    norm_num
  have h := (WantedExt.Physics.spatialInertia_kineticEnergy (fixedAxisMotion body 1 0) hm
    body_data.2.1 motion_hypotheses.2.2).2.2.2 t hR (differentiableAt_const _)
  have hv : (fixedAxisMotion body 1 0).centerOfMassVelocity t = 0 := by
    simp [RigidBodyMotion.centerOfMassVelocity, fixedAxisMotion, Time.derivVec_const]
  dsimp only at h
  simp only [hω, hv] at h
  have he := h.1
  norm_num [fixedAxisMotion, body_data.1, body_data.2.2, inertialToBodyVec,
    Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three] at he
  exact he

/-- `PhyslibExtTest.ClassicalMechanics.RigidBody.SpatialInertia.kineticEnergy_pos_of_nonzero_twist`
gives positive kinetic energy for positive mass, positive-definite inertia, a body frame centered at
the centre of mass, differentiable orientation and centre-of-mass trajectory, and a nonzero physical
twist. -/
private theorem kineticEnergy_pos_of_nonzero_twist (M : RigidBodyMotion 3) (hm : 0 < M.mass)
    (hc : M.centerOfMass = 0) (hI : (M.inertiaTensorAbout M.centerOfMass).PosDef) (t : Time)
    (hR : DifferentiableAt ℝ (fun s => (M.orientation s).1) t)
    (hcom : DifferentiableAt ℝ M.comTrajectory t)
    (hV : Sum.elim (M.bodyAngularVelocity t)
      (inertialToBodyVec (M.orientation t) (M.centerOfMassVelocity t : Fin 3 → ℝ)) ≠ 0) :
    0 < M.kineticEnergy t := by
  have h := WantedExt.Physics.spatialInertia_kineticEnergy M hm hc hI
  have hp := h.2.1.dotProduct_mulVec_pos hV
  rw [(h.2.2.2 t hR hcom).2]
  exact mul_pos (by norm_num) (by simpa using hp)

end PhyslibExtTest.ClassicalMechanics.RigidBody.SpatialInertia
