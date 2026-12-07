/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

import MathlibExt.RepresentationTheory.Continuous.ContinuousCocycleClass
import Mathlib.Topology.Instances.Int
meta import Mathlib.Tactic.NormNum

/-!
# A nonzero continuous integer one-cocycle

The discrete infinite cyclic group acts trivially on the integers. Its additive coordinate
is a continuous cocycle, and homogenization has value one on the pair of group coordinates
zero and one. Every invariant homogeneous zero-cochain is constant, so every degree-zero
boundary has value zero on that pair. The actual continuous-cohomology class map is therefore
nonzero, by the rank-one boundary criterion.
-/

open CategoryTheory ContinuousCohomology

noncomputable section

namespace MathlibExtTest.ContinuousCocycle

abbrev G := Multiplicative ℤ
abbrev X : TopRep.{0} ℤ G := TopRep.of (ContRepresentation.trivial ℤ G ℤ)
abbrev K := TopRep.homogeneousCochains X

def c (g : G) : ℤ := g.toAdd

lemma cocycle (g h : G) : c (g * h) = X.ρ g (c h) + c g := by
  change g.toAdd + h.toAdd = h.toAdd + g.toAdd
  exact add_comm _ _

lemma joint_continuity : Continuous (fun p : G × G => X.ρ p.1 (c (p.1⁻¹ * p.2))) :=
  continuous_of_discreteTopology

def y : K.X 1 := homOneCochain X c joint_continuity

lemma value_one : y.val (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) = 1 := by
  change -((0 : ℤ)) + 1 = 1
  norm_num

lemma zero_cochain_constant (b : K.X 0) :
    b.val (Multiplicative.ofAdd 1) = b.val (Multiplicative.ofAdd 0) := by
  have h := congrArg
    (fun f : C(G, ℤ) => f (Multiplicative.ofAdd 0))
    (b.property (Multiplicative.ofAdd (-1)))
  change b.val ((Multiplicative.ofAdd (-1))⁻¹ * Multiplicative.ofAdd 0) =
    b.val (Multiplicative.ofAdd 0) at h
  have hg : (Multiplicative.ofAdd (-1))⁻¹ * Multiplicative.ofAdd 0 =
      Multiplicative.ofAdd 1 := by
    change Multiplicative.ofAdd (-(-1 : ℤ) + 0) = Multiplicative.ofAdd 1
    norm_num
  rw [hg] at h
  exact h

lemma boundary_value_zero (b : K.X 0) :
    ((K.d 0 1).hom b).val (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) = 0 := by
  rw [TopRep.homogeneousCochains.d_apply]
  change b.val (Multiplicative.ofAdd 1) - b.val (Multiplicative.ofAdd 0) = 0
  rw [zero_cochain_constant, sub_self]

example : ((K.d 1 2).hom y) = 0 :=
  homOneCochain_mem_ker X c cocycle joint_continuity

example : y.val (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) ≠ 0 := by
  rw [value_one]
  exact one_ne_zero

example : oneCohomClassMor X c cocycle joint_continuity ≠ 0 := by
  intro hzero
  let z : TopModuleCat.of ℤ (ULift.{0} ℤ) ⟶ K.X 1 :=
    TopModuleCat.ofHom
      ((ContinuousLinearMap.toSpanSingleton ℤ y).comp
        (ContinuousLinearEquiv.ulift : ULift.{0} ℤ ≃L[ℤ] ℤ).toContinuousLinearMap)
  have hz : z ≫ K.d 1 2 = 0 := by
    ext r
    change (K.d 1 2).hom (r.down • y) = 0
    have hy : (K.d 1 2).hom y = 0 :=
      homOneCochain_mem_ker X c cocycle joint_continuity
    rw [map_smul, hy]
    exact smul_zero r.down
  have hz_one : z.hom (ULift.up 1) = y := by
    change (1 : ℤ) • y = y
    exact one_smul ℤ y
  have hclass : K.liftCycles z 2 (by simp) hz ≫ K.homologyπ 1 = 0 := hzero
  obtain ⟨w, hw⟩ := rankOne_zeroClass_eq_boundary X y hz hclass
  have h := congrArg
    (fun f : TopModuleCat.of ℤ (ULift.{0} ℤ) ⟶ K.X 1 =>
      (f.hom (ULift.up 1)).val (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1)) hw
  have hd := boundary_value_zero (w.hom (ULift.up 1))
  change (z.hom (ULift.up 1)).val (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) =
    ((K.d 0 1).hom (w.hom (ULift.up 1))).val
      (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) at h
  rw [hz_one, value_one, hd] at h
  exact one_ne_zero h

end MathlibExtTest.ContinuousCocycle
