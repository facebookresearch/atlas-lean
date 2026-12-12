/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.ConeAttachmentRetraction
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Tactic

/-! The attaching set need not be contractible itself, and an empty attaching space
still has a cone point. -/

open CategoryTheory ConeAttachment Set
noncomputable section
namespace ConeAttachmentTest
private abbrev R := TopCat.of ℝ
private abbrev ends : Set ℝ := {0, 1}

-- The two ends do not contract in the subspace, but the cone attachment does
-- retract to the old real line, taking its apex to 7.
example : ¬ContractibleSpace ends ∧
    ∃ e : Extensions (TopCat.ofHom (ContinuousMap.subtypeVal ends)) (𝟙 R),
      e.val (apex (TopCat.ofHom (ContinuousMap.subtypeVal ends))) = 7 := by
  constructor
  · intro hc
    have : Finite ends := finite_coe_iff.mpr (Set.toFinite ends)
    have hd : DiscreteTopology ends := (Set.toFinite ends).isDiscrete.to_subtype
    have hu := (isPreconnected_univ (α := ends)).subsingleton
    have ne : (⟨0, by simp [ends]⟩ : ends) = ⟨1, by simp [ends]⟩ := hu (mem_univ _) (mem_univ _)
    exact zero_ne_one (congrArg Subtype.val ne)
  · apply (prescribed_apex ..).mpr
    refine ⟨{ toFun := fun z ↦ (1 - z.1.val) * z.2.val + z.1.val * 7
              continuous_toFun := by fun_prop
              map_zero_left := fun x ↦ by simp
              map_one_left := fun x ↦ by
                change (1 - (1 : unitInterval).val) * x.val + _ = (7 : ℝ); simp }⟩

-- Attaching an empty subspace to an empty space still adds one actual apex.
-- It cannot retract to the empty old space.
example : ¬ ∃ r : Space (TopCat.ofHom (ContinuousMap.subtypeVal (∅ : Set PEmpty.{1}))) ⟶
    TopCat.of PEmpty.{1}, old _ ≫ r = 𝟙 _ := by
  intro h; obtain ⟨x, _⟩ := (retract_iff (X := TopCat.of PEmpty.{1}) ∅).mp h; exact x.elim

-- With two possible target values and no attaching points, the apex, not the
-- restrictions to the cone tracks, distinguishes the two extensions.
example (X : TopCat.{0}) (i : TopCat.of PEmpty.{1} ⟶ X) (g : X ⟶ TopCat.of Bool) :
    ∃ e f : Extensions i g, e.val (apex i) ≠ f.val (apex i) ∧
      ∀ (a : PEmpty.{1}) (t : unitInterval), e.val (ray i (t, a)) = f.val (ray i (t, a)) := by
  let k := emptyCoordinates i g
  refine ⟨k.symm false, k.symm true, ?_, fun a ↦ a.elim⟩
  intro h
  rw [← emptyCoordinates_apply i g (k.symm false), ← emptyCoordinates_apply i g (k.symm true)] at h
  change k (k.symm false) = k (k.symm true) at h
  simp at h


-- Nonempty obstruction: a cone on the identity of a disconnected two-point space cannot
-- retract onto the old space. The apex would have to be joined to both points at once.
example : ¬ ∃ r : Space (𝟙 (TopCat.of Bool)) ⟶ TopCat.of Bool, old _ ≫ r = 𝟙 _ := by
  rintro ⟨r, hr⟩
  obtain ⟨y, ⟨H⟩⟩ := (extend_iff_nullhomotopic (𝟙 (TopCat.of Bool)) (𝟙 _)).mp ⟨⟨r, hr⟩⟩
  have joined (x : Bool) : x = y := by
    let p : Path x y := H.evalAt x
    exact (isPreconnected_range p.continuous).subsingleton p.source_mem_range p.target_mem_range
  exact Bool.false_ne_true ((joined false).trans (joined true).symm)

end ConeAttachmentTest

open FundamentalGroup
namespace CircleWhiskerRegression
private abbrev T := TopCat.of UnitAddCircle
private abbrev b : T := ((0 : ℝ) : UnitAddCircle)
private abbrev p := AddCircle.zsmulLoop (1 : ℝ) 0 1
private abbrev e := along (𝟙 T) b (Path.refl b)
private abbrev f := along (𝟙 T) b p
-- Equal endpoint values do not suffice to hold the endpoint still throughout the homotopy.
example : e.val (apex (pointMap b)) = f.val (apex (pointMap b)) ∧ Nonempty (Relative e f) ∧
    ¬ e.val.hom.HomotopicRel f.val.hom (range (old (pointMap b)) ∪ {apex (pointMap b)}) := by
  refine ⟨(along_apex ..).trans (along_apex ..).symm, ?_, ?_⟩
  · obtain ⟨H, _⟩ := along_free (𝟙 T) b p; exact ⟨H⟩
  · intro K
    have h := (along_fixed_iff (𝟙 T) b (.refl b) p).mp K
    have n := congrArg (fun q : Path.Homotopic.Quotient b b ↦ AddCircle.windingNumber (fromPath q))
      (Path.Homotopic.Quotient.eq.mpr h)
    have z : AddCircle.windingNumber (fromPath (.mk (.refl b))) = 0 := by
      change (AddCircle.windingNumberIso b (1 : FundamentalGroup T b)).toAdd = 0
      rw [map_one]; rfl
    exact zero_ne_one (α := ℤ) (z.symm.trans (n.trans (AddCircle.windingNumber_zsmulLoop 0 1)))
end CircleWhiskerRegression
