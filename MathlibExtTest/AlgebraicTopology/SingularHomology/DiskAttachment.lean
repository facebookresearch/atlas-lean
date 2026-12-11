/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ProjectiveSpace.HyperplaneHomology
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.Data.ZMod.Basic

/-! # An interval with identified endpoints and the projective hyperplane -/

open CategoryTheory Limits ZeroObject Topology AlgebraicTopology DiskAttachment

noncomputable section
namespace AttachedCellTest

private abbrev pt := TopCat.of PUnit.{1}
private abbrev D := TopCat.disk.{0} 1
private abbrev S := TopCat.diskBoundary.{0} 1
private abbrev inc := TopCat.diskBoundaryInclusion.{0} 1
private abbrev a : S ⟶ pt := TopCat.isTerminalPUnit.from S
private abbrev Y := pushout a inc
private abbrev r : pt ⟶ Y := pushout.inl _ _
private abbrev c : D ⟶ Y := pushout.inr _ _
private abbrev sq := IsPushout.of_hasPushout a inc
private lemma emb : IsEmbedding r := by
  let back : Y ⟶ pt := TopCat.isTerminalPUnit.from _
  apply IsEmbedding.of_comp r.hom.continuous back.hom.continuous
  have eq : back ∘ r = id := funext fun _ => Subsingleton.elim ..
  rw [eq]; exact IsEmbedding.id

private abbrev G := AddCommGrpCat.of (ZMod 4)
private abbrev P := TopPair.of inc (boundaryEmbedding 1).isEmbedding
private abbrev Q := TopPair.of r emb
private abbrev F := relativeSingularHomologyFunctor AddCommGrpCat.{0} G 1
private abbrev e : F.obj P ≅ F.obj Q := (coefficientIso sq emb 1).app G
private abbrev coord : F.obj Q ≅ G := sphereBoundaryIso sq emb G 0 ≪≫ sphereZeroReducedH0Iso G

private lemma loopBoundary : (relativeSingularBoundary _ G 0).app Q = 0 := by
  rw [boundary_eq sq emb G 0]
  have hz : (reducedSingularHomologyι _ G 0).app S ≫
      ((singularHomologyFunctor _ 0).obj G).map a = 0 :=
    NatTrans.congr_app (reducedSingularHomologyι_comp_augmentation _ G 0) S
  rw [hz, comp_zero]; rfl

private lemma intervalBoundary_injective :
    Function.Injective ((relativeSingularBoundary _ G 0).app P) := by
  let E := EuclideanSpace ℝ (Fin 1)
  have : ContractibleSpace (Metric.closedBall (0 : E) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  have : ContractibleSpace P.fst :=
    (Homeomorph.ulift (X := Metric.closedBall (0 : E) 1)).contractibleSpace
  let b := relativeSingularHomologyReducedIsoOfContractibleAmbient AddCommGrpCat.{0} G P 0
  let j := (reducedSingularHomologyι AddCommGrpCat.{0} G 0).app S
  have hj : Mono j := by
    rw [show j = (reducedSingularHomologyObjIso _ G 0 S).hom ≫
      kernel.ι ((singularHomologyAugmentation _ G 0).app S) from
      (reducedSingularHomologyObjIso_hom_ι _ G 0 S).symm]; infer_instance
  have h : b.hom ≫ j = (relativeSingularBoundary _ G 0).app P :=
    relativeSingularHomologyReducedIsoOfContractibleAmbient_hom_ι _ G P 0
  rw [← h]; exact (AddCommGrpCat.mono_iff_injective j).mp hj |>.comp
    ((AddCommGrpCat.mono_iff_injective b.hom).mp inferInstance)

-- Both ends are attached to the same point. The actual characteristic map transports an
-- order-four class; its boundary in the disk pair is nonzero, but in the loop pair it is zero.
example : ∃ x : F.obj P,
    let z := F.map (pairMap sq emb) x
    coord.hom z = (1 : ZMod 4) ∧ 2 • z ≠ 0 ∧ 4 • z = 0 ∧
      (relativeSingularBoundary _ G 0).app P x ≠ 0 ∧
      (relativeSingularBoundary _ G 0).app Q z = 0 := by
  let z := coord.inv (1 : ZMod 4)
  let x := e.inv z
  have he : e.hom = F.map (pairMap sq emb) := coefficientIso_hom_app sq emb G 1
  have hx : F.map (pairMap sq emb) x = z := by rw [← he]; exact Iso.inv_hom_id_apply e z
  have hz : coord.hom z = (1 : ZMod 4) := Iso.inv_hom_id_apply coord _
  refine ⟨x, ?_⟩; dsimp only; rw [hx]
  refine ⟨hz, ?_, ?_, ?_, ?_⟩
  · intro h; have h' := congrArg coord.hom.hom h
    rw [map_nsmul, map_zero, hz] at h'; exact (by decide : 2 • (1 : ZMod 4) ≠ 0) h'
  · change 4 • coord.inv.hom (1 : ZMod 4) = 0
    rw [← map_nsmul, show 4 • (1 : ZMod 4) = 0 by decide, map_zero]
  · intro h
    have x0 := intervalBoundary_injective (h.trans (map_zero _).symm)
    rw [x0, map_zero] at hx
    exact (by decide : (0 : ZMod 4) ≠ 1)
      (coord.hom.hom.map_zero.symm.trans ((congrArg coord.hom hx).trans hz))
  · rw [loopBoundary]; rfl

-- A concrete point at the cutoff does not enter the open neighborhood. The disk map is
-- noninjective: the two poles of its boundary are distinct and have exactly the same image.
example : (∃ w : D, ‖w.down.val‖ = 1 / 2 ∧ c w ∉ neighborhood sq) ∧
    r PUnit.unit ∈ neighborhood sq ∧ ¬Function.Injective c := by
  let u := (northPt 0).val
  have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (northPt 0).property
  have hnorm : ‖(1 / 2 : ℝ) • u‖ = 1 / 2 := by rw [norm_smul, hu, mul_one]; norm_num
  let w : D := .up ⟨(1 / 2 : ℝ) • u,
    mem_closedBall_zero_iff.mpr (hnorm.trans_le (by norm_num))⟩
  refine ⟨⟨w, hnorm, fun hw => ?_⟩, old_mem_neighborhood sq _, ?_⟩
  · exact (lt_irrefl (1 / 2 : ℝ)) (hnorm ▸ (disk_mem_neighborhood sq w).mp hw)
  · intro hc
    let v : S := .up (northPt 0)
    let z : S := .up (southPt 0)
    have h : c (inc v) = c (inc z) := (ConcreteCategory.congr_hom sq.w v).symm.trans
      (ConcreteCategory.congr_hom sq.w z)
    exact northPt_ne_southPt 0 (congrArg ULift.down ((boundaryEmbedding 1).injective (hc h)))

private abbrev projectiveGroup (n k : ℕ) :=
  (relativeSingularHomologyFunctor _ G k).obj (Projectivization.HyperplaneHomology.pair n)

-- This is the actual relative group of CP² and its line, not H₂(CP²) or the homology of
-- a freely specified chain model. At the starting stage the degree-zero group survives.
example : Nonempty (projectiveGroup 0 0 ≅ G) ∧ IsZero (projectiveGroup 2 2) ∧
    Nonempty (projectiveGroup 2 4 ≅ G) := by
  exact ⟨⟨Projectivization.HyperplaneHomology.relativeIso 0 0 G⟩,
    (isZero_zero AddCommGrpCat.{0}).of_iso (Projectivization.HyperplaneHomology.relativeIso 2 2 G),
    ⟨Projectivization.HyperplaneHomology.relativeIso 2 4 G⟩⟩

end AttachedCellTest
