/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.RestrictionDetection
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homotopy.Product
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Tactic

noncomputable section

open Set Function CoverRestriction

namespace CoverRestrictionTest

private abbrev T := UnitAddCircle
private abbrev X := T × ℝ
private abbrev axis : Set X := {z | z.2 = 0}
private abbrev a : axis := ⟨(0, 0), rfl⟩
private def chart : axis ≃ₜ T where
  toFun z := z.val.1
  invFun t := ⟨(t, 0), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.property.symm)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _
private instance : LocallyPathConnectedSpace T :=
  ((AddCircle.isCoveringMap_coe (1 : ℝ)).isQuotientMap
    QuotientAddGroup.mk_surjective).locallyPathConnectedSpace
private instance : LocallyPathConnectedSpace axis := chart.symm.locallyPathConnectedSpace
private instance : PathConnectedSpace axis := chart.symm.pathConnectedSpace

-- Every cylinder loop is represented in the central circle, since its height loop contracts.
private lemma onto : Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal axis) a) := by
  intro g
  obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  let s : Path a a := (r.map continuous_fst).map chart.symm.continuous
  refine ⟨FundamentalGroup.fromPath (.mk s), ?_⟩
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk (s.map continuous_subtype_val) = g.asHom
  refine Eq.trans ?_ hr
  apply Path.Homotopic.Quotient.eq.mpr
  obtain ⟨h⟩ := SimplyConnectedSpace.paths_homotopic (Path.refl (0 : ℝ)) (r.map continuous_snd)
  have hh := Path.Homotopic.prodHomotopy (Path.Homotopy.refl (r.map continuous_fst)) h
  exact ⟨hh⟩

private abbrev p (n : ℕ) : X → X := Prod.map (fun t : T ↦ n • t) id
private lemma cov (n : ℕ) [NeZero n] : IsCoveringMap (p n) :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).isCoveringMap.prodMap
    (Homeomorph.refl ℝ).isCoveringMap

-- A genuine noninvertible map of covers: the four-sheet cover maps to the two-sheet cover
-- by doubling the angle. The inverse restriction extends that very map away from the axis.
private def doubling : {H : C(X, X) // p 2 ∘ H = p 4} :=
  ⟨⟨p 2, (cov 2).continuous⟩, funext fun z ↦ by
    refine Prod.ext ?_ rfl
    change 2 • (2 • z.1) = 4 • z.1
    rw [← mul_smul]; rfl⟩
private abbrev maps := mapEquiv a onto (cov 4) (cov 2)
private def axisDouble : {k : C((p 4) ⁻¹' axis, (p 2) ⁻¹' axis) //
    axis.restrictPreimage (p 2) ∘ k = axis.restrictPreimage (p 4)} := by
  let k : C((p 4) ⁻¹' axis, X) := ⟨fun z ↦ (2 • z.val.1, 0), by fun_prop⟩
  have hk (z : (p 4) ⁻¹' axis) : k z ∈ (p 2) ⁻¹' axis := rfl
  refine ⟨⟨fun z ↦ ⟨k z, hk z⟩, k.continuous.subtype_mk hk⟩, funext fun z ↦ ?_⟩
  apply Subtype.ext
  refine Prod.ext ?_ z.property.symm
  change 2 • (2 • z.val.1) = 4 • z.val.1
  rw [← mul_smul]; rfl

example (x : T) : ((maps doubling).val ⟨(x, 0), rfl⟩).val = (2 • x, 0) :=
  mapEquiv_apply a onto (cov 4) (cov 2) doubling _
example (x : T) : (maps.symm axisDouble).val (x, 17) = (2 • x, 17) := by
  have h : maps.symm axisDouble = doubling := by
    apply maps.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext; apply DFunLike.ext
    intro z; apply Subtype.ext
    rw [mapEquiv_apply]
    exact Prod.ext rfl z.property.symm
  rw [h]; rfl

private def half : T := ZMod.toAddCircle (1 : ZMod 2)
private lemma twice_half : 2 • half = 0 := by
  change 2 • ZMod.toAddCircle (1 : ZMod 2) = 0
  rw [← map_nsmul, show 2 • (1 : ZMod 2) = 0 by decide, map_zero]
private lemma half_ne : half ≠ 0 := by
  exact fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (ZMod.toAddCircle_eq_zero.mp h)
private def shift : deck (p 2) :=
  ⟨Homeomorph.addRight (half, (0 : ℝ)), funext fun z ↦ by
    apply Prod.ext
    · change 2 • (z.1 + half) = 2 • z.1
      rw [nsmul_add, twice_half, add_zero]
    · change z.2 + 0 = z.2; simp⟩
private abbrev D := deckEquiv a onto (cov 2)
example (x : T) : (D shift • (⟨(x, 0), rfl⟩ : (p 2) ⁻¹' axis)).val = (x + half, 0) := by
  rw [deckEquiv_apply]
  change (x + half, (0 : ℝ) + 0) = _
  simp
example (d : deck (axis.restrictPreimage (p 2))) (z : (p 2) ⁻¹' axis) :
    (D.symm d) • z.val = (d • z).val := by
  rw [← deckEquiv_apply a onto (cov 2) (D.symm d) z]
  exact congrArg (fun k : deck (axis.restrictPreimage (p 2)) ↦ (k • z).val) (D.apply_symm_apply d)

-- Merely restricting a connected double circle cover to one base point loses information:
-- a continuous map of the restricted fiber may collapse the two sheets and cannot extend.
private abbrev two (x : T) := 2 • x
private abbrev point : Set T := {0}
private abbrev zeroLift : two ⁻¹' point := ⟨0, nsmul_zero 2⟩
private abbrev otherLift : two ⁻¹' point := ⟨half, twice_half⟩
private def collapse : C(two ⁻¹' point, two ⁻¹' point) := .const _ zeroLift
example : point.restrictPreimage two ∘ collapse = point.restrictPreimage two :=
  funext fun _ ↦ Subsingleton.elim _ _

example : ¬ ∃ h : C(T, T), two ∘ h = two ∧ ∀ z : two ⁻¹' point, h z.val = (collapse z).val := by
  rintro ⟨h, hc, h0⟩
  have he := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap
  have hh := he.eq_of_comp_eq h.continuous continuous_id hc (0 : T) (h0 zeroLift)
  exact half_ne ((congrFun hh half).symm.trans (h0 otherLift))

end CoverRestrictionTest
