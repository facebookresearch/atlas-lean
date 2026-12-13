/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FiberBundle.QuaternionicSpan.SphereQuotient
import Mathlib.Tactic

/-! # Orientation and quotient tests for the quaternionic span bundle -/

noncomputable section
open Set Metric Function Projectivization Projectivization.QuaternionicSpan
open scoped Quaternion LinearAlgebra.Projectivization

namespace QuaternionicSpanTest


private def q : Fin 2 → ℍ := ![1, (Complex.I : ℍ)]
private lemma q0 : q 0 ≠ 0 := one_ne_zero
private lemma q1 : q 1 ≠ 0 := by
  intro h; have e := congrArg QuaternionAlgebra.imI h; norm_num [q] at e
private lemma q_ne : q ≠ 0 := fun e => q0 (congrFun e 0)
private def b := mk ℍᵐᵒᵖ q q_ne
private def a : Fin 2 → ℂ := ![1,1]
private lemma a_ne : a ≠ 0 := fun e => one_ne_zero (congrFun e 0 : (1 : ℂ) = 0)
private def unitLine : ℙ ℂ (Fin 2 → ℂ) := mk ℂ a a_ne
private def b0 : coordinateOpen (0 : Fin 2) := ⟨b, (mem_coordinateOpen_mk 0 q q_ne).mpr q0⟩
private def b1 : coordinateOpen (1 : Fin 2) := ⟨b, (mem_coordinateOpen_mk 1 q q_ne).mpr q1⟩
private def x := ((chart (0 : Fin 2)).symm (b0,unitLine)).val
private lemma xbase : projection x = b := projection_chart_symm 0 b0 unitLine
private def coord : ℙ ℂ (Fin 2 → ℂ) := ((chart (1 : Fin 2))
  ⟨x, show projection x ∈ coordinateOpen 1 by rw [xbase]; exact b1.2⟩).2

-- Switch from chart 0 to chart 1 above [1:i], starting with the fibre point of 1+j.
-- Left multiplication gives i+k, whereas right multiplication gives i-k. The two
-- complex lines are genuinely distinct (not merely different vector representatives).
example : coord = mk ℂ (![Complex.I,-Complex.I] : Fin 2 → ℂ) (by
    intro h; exact Complex.I_ne_zero (congrFun h 0)) ∧ coord ≠ unitLine := by
  have e := chart_change 0 1 q q0 q1 a a_ne
  have ha : quaternion a = (⟨1,0,1,0⟩ : ℍ) := by
    ext <;> norm_num [quaternion, a]
  have v : quaternion.symm ((q 1 * (q 0)⁻¹) * quaternion a) = ![Complex.I,-Complex.I] := by
    rw [ha]; ext j; fin_cases j <;> apply Complex.ext <;> norm_num [quaternion, q]
  have hm : (![Complex.I,-Complex.I] : Fin 2 → ℂ) ≠ 0 := fun h => Complex.I_ne_zero (congrFun h 0)
  have h : coord = mk ℂ (![Complex.I,-Complex.I] : Fin 2 → ℂ) hm := by
    refine e.trans ?_; congr 1
  refine ⟨h,?_⟩; rw [h]; intro he
  obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp he
  have h0 := congrFun hc 0; have h1 := congrFun hc 1
  change c * 1 = Complex.I at h0; change c * 1 = -Complex.I at h1
  have bad := congrArg Complex.im (h0.symm.trans h1); norm_num at bad

-- Reversing the multiplication would preserve the original complex line: it is just
-- right complex rescaling by i. This is the other side of the inequality above.
example : mk ℂ (quaternion.symm (quaternion a * q 1)) (by
    intro e; have h := congrArg quaternion e
    simp [quaternion_ne_zero.mpr a_ne, q1] at h) = unitLine := by
  apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨Complex.I, quaternion.injective ?_⟩
  rw [quaternion_smul, quaternion.apply_symm_apply]; rfl

-- The quotient by S¹ is finer than the quaternionic Hopf quotient, already for two
-- quaternionic entries. The real coordinate vector 1 and the perpendicular direction j
-- span different complex lines but the same right quaternionic line.
private def e (j : Fin 2) : sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 :=
  ⟨EuclideanSpace.single (0,j) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

example : CellAttachment.attaching (EuclideanSpace ℂ (Fin 2 × Fin 2)) (e 0) ≠
      CellAttachment.attaching (EuclideanSpace ℂ (Fin 2 × Fin 2)) (e 1) ∧
    projection (CellAttachment.attaching (EuclideanSpace ℂ (Fin 2 × Fin 2)) (e 0)) =
      projection (CellAttachment.attaching (EuclideanSpace ℂ (Fin 2 × Fin 2)) (e 1)) := by
  constructor
  · intro he
    obtain ⟨c,hc⟩ := (sphere_quotient.2.1 _ _).mp he
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2 × Fin 2) => v (0,0)) hc
    simp [e, EuclideanSpace.single] at h
  · rw [eq_comm, sphere_quotient.2.2.2]
    let j : ℍ := ⟨0,0,1,0⟩
    have hj : ‖j‖ = 1 := by
      have h := Quaternion.normSq_eq_norm_mul_self j
      norm_num [Quaternion.normSq_def', j] at h; nlinarith [norm_nonneg j]
    refine ⟨⟨j,mem_sphere_zero_iff_norm.mpr hj⟩,?_⟩
    intro i; fin_cases i <;> ext <;>
      norm_num [e, block, quaternion, EuclideanSpace.single, PiLp.single_apply, j]

end QuaternionicSpanTest
