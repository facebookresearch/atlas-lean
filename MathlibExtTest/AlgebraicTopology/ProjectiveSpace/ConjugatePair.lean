/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.ProjectiveSpace.ConjugatePair
import MathlibExt.Topology.Compactification.OnePoint.ProjectiveLineHomeomorph
import MathlibExt.Topology.Homotopy.SphereSimplyConnected
import Mathlib.Tactic

/-! # Affine coordinates and monodromy in complex projective dimension one -/

open Function Projectivization Projectivization.ConjugatePair
open scoped LinearAlgebra.Projectivization ComplexConjugate OnePoint
noncomputable section
namespace ConjugatePairLineTest
private abbrev coord := OnePoint.equivProjectivization ℂ
private def affine : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  ((OnePoint.homeomorphProjectivization ℂ).trans (twist 1)).trans
    (OnePoint.homeomorphProjectivization ℂ).symm

private lemma op0 (v : Fin 2 → ℂ) : operator 1 v 0 = conj (v 1) := operator_even v (0 : Fin 1)
private lemma op1 (v : Fin 2 → ℂ) : operator 1 v 1 = -conj (v 0) := operator_odd v (0 : Fin 1)

example (z : ℂ) : affine (z : OnePoint ℂ) =
    if z = 0 then ∞ else ((-(conj z)⁻¹ : ℂ) : OnePoint ℂ) := by
  classical
  change coord.symm (twist 1 (coord (z : OnePoint ℂ))) = _
  rw [OnePoint.equivProjectivization_apply_coe, twist_mk,
    OnePoint.equivProjectivization_symm_apply_mk, op0, op1]
  by_cases hz : z = 0 <;> simp [hz]

example : affine ∞ = (0 : ℂ) := by
  change coord.symm (twist 1 (coord ∞)) = _
  rw [OnePoint.equivProjectivization_apply_infinity, twist_mk,
    OnePoint.equivProjectivization_symm_apply_mk, op0, op1]; simp

-- The projected path from a line to its partner is the unique nonidentity class
-- in this dimension. The result is about the orbit space, not the original CP¹.
example (p : Lines 1) (γ : Path p (twist 1 p)) : Bijective (exchange p) ∧
    FundamentalGroup.fromPath (.mk (closePartnerPath γ)) ≠ 1 := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_of_three_le_finrank (by simp)
  have : SimplyConnectedSpace (Lines 1) :=
    complexProjectiveLineHomeomorphSphere.toHomotopyEquiv.simplyConnectedSpace
  refine ⟨⟨?_, exchange_surjective p⟩, ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, exchange_kernel]
    have : Subsingleton (FundamentalGroup.map (project 1) p).range :=
      (Set.subsingleton_coe _).mpr (FundamentalGroup.map (project 1) p).subsingleton_coe_range
    exact Subgroup.eq_bot_of_subsingleton _
  · intro eq
    have h := exchange_partner γ
    rw [eq, map_one] at h
    exact (by decide : (0 : ZMod 2) ≠ 1) (congrArg Multiplicative.toAdd h)

-- A positive square is not an obstruction. Twice coordinate conjugation on C²
-- squares to 4; it fixes the line of (1,1) but moves the line of (i,1).
private def twiceConj : (Fin 2 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 2 → ℂ) where
  toFun x i := 2 * conj (x i)
  map_add' x y := by funext i; simp [mul_add]
  map_smul' a x := by funext i; simp [mul_left_comm]
private lemma twice_cont : Continuous twiceConj := by
  apply continuous_pi; intro i; change Continuous fun x : Fin 2 → ℂ ↦ 2 * conj (x i); fun_prop
private lemma twice_sq (x : Fin 2 → ℂ) : twiceConj (twiceConj x) = ((4 : ℝ) : ℂ) • x := by
  funext i; change 2 * conj (2 * conj (x i)) = _
  rw [map_mul, map_ofNat, Complex.conj_conj]; change 2 * (2 * x i) = (4 : ℂ) * x i; ring
private abbrev positiveAction := action twiceConj twice_cont (r := 4) (by norm_num) twice_sq

example : (∃ p, positiveAction p = p) ∧ ¬∀ p, positiveAction p = p := by
  refine ⟨(fixed_iff_positive twiceConj twice_cont (by norm_num) twice_sq).mpr (by norm_num), ?_⟩
  intro hall
  let v : Fin 2 → ℂ := ![Complex.I, 1]
  have hv : v ≠ 0 := by intro e; have := congrFun e 1; exact one_ne_zero (α := ℂ) this
  obtain ⟨a, eq⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp ((action_mk twiceConj twice_cont
    (r := 4) (by norm_num) twice_sq v hv).symm.trans (hall (mk ℂ v hv)))
  have ha := congrFun eq 1; change a * 1 = 2 * conj 1 at ha; simp at ha
  have hi := congrFun eq 0; change a * Complex.I = 2 * conj Complex.I at hi
  rw [ha] at hi; have e := congrArg Complex.im hi; norm_num at e

end ConjugatePairLineTest
