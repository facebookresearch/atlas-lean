/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.FiniteLimits

/-!
On the rational dual numbers, the identity and negation of the square-zero direction
agree on scalars but not on the generator. The comparison from the chosen augmented
equalizer to the chosen ordinary equalizer retains these same points.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AugmentedWeilAlgebra

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.EqualizerComparison

private abbrev W : AugmentedWeilAlgebra.{0} ℚ := finiteSquareZero ℚ 1
private abbrev F : AugmentedWeilAlgebra.{0} ℚ ⥤ CommAlgCat.{0} ℚ := forgetToCommAlgCat
private abbrev identity : W ⟶ W := 𝟙 W
private abbrev negDirections : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) := -LinearMap.id
private abbrev opposite : W ⟶ W := finiteSquareZeroMap ℚ negDirections
private abbrev S := equalizerWeil identity opposite
private abbrev A := equalizer identity opposite
private abbrev O := equalizer (F.map identity) (F.map opposite)
private abbrev ordinaryLeg : O ⟶ F.obj W := equalizer.ι (F.map identity) (F.map opposite)
private abbrev augmentedLeg : F.obj A ⟶ F.obj W := F.map (equalizer.ι identity opposite)
private abbrev compare : F.obj A ⟶ O := equalizerComparison identity opposite F
private abbrev chosen : A ≅ S :=
  limit.isoLimitCone ⟨equalizerWeilFork identity opposite, equalizerWeilIsLimit identity opposite⟩

private theorem chosen_leg : F.map chosen.hom ≫ F.map (equalizerWeilι identity opposite) =
    augmentedLeg := by
  rw [← F.map_comp]
  exact congrArg (fun h : A ⟶ W ↦ F.map h)
    (limit.isoLimitCone_hom_π _ WalkingParallelPair.zero)

private theorem compare_leg : compare ≫ ordinaryLeg = augmentedLeg :=
  equalizerComparison_comp_π identity opposite F

private theorem augmented_injective : Function.Injective augmentedLeg.hom := by
  intro x y h
  have e := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom chosen_leg)
  have hc : (F.map chosen.hom).hom x = (F.map chosen.hom).hom y :=
    Subtype.ext ((e x).trans (h.trans (e y).symm))
  exact (CommAlgCat.algEquivOfIso (F.mapIso chosen)).injective hc

private theorem ordinary_condition (z : O) :
    (F.map identity).hom (ordinaryLeg.hom z) = (F.map opposite).hom (ordinaryLeg.hom z) :=
  DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (equalizer.condition
    (F.map identity) (F.map opposite))) z

/-- The original comparison is invertible for this pair: its inverse uses the same
ordinary inclusion, factored through the actual augmented equalizer carrier. -/
private theorem comparison_isIso : IsIso compare := by
  let backToCarrier : O ⟶ F.obj S := CommAlgCat.ofHom
    (ordinaryLeg.hom.codRestrict (AlgHom.equalizer (F.map identity).hom (F.map opposite).hom)
      ordinary_condition)
  have hcarrier : backToCarrier ≫ F.map (equalizerWeilι identity opposite) = ordinaryLeg := rfl
  let back := backToCarrier ≫ F.map chosen.inv
  have hback : back ≫ augmentedLeg = ordinaryLeg := by
    have hi : F.map chosen.inv ≫ augmentedLeg = F.map (equalizerWeilι identity opposite) := by
      rw [← chosen_leg, ← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]
    change (backToCarrier ≫ F.map chosen.inv) ≫ augmentedLeg = _
    rw [Category.assoc, hi, hcarrier]
  refine ⟨⟨back, ?_, ?_⟩⟩
  · apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    apply augmented_injective
    change ((compare ≫ back) ≫ augmentedLeg).hom x = ((𝟙 _) ≫ augmentedLeg).hom x
    rw [Category.assoc, hback, compare_leg, Category.id_comp]
  · apply equalizer.hom_ext
    rw [Category.assoc, compare_leg, hback, Category.id_comp]

private local instance : IsIso compare := comparison_isIso

private def readCoords (x : W.carrier) : ℚ × ℚ := (x.down.fst, x.down.snd 0)
private def epsilon : W.carrier := ULift.up (TrivSqZeroExt.inr (fun _ ↦ (1 : ℚ)))

private def positive : S.carrier := ⟨algebraMap ℚ W.carrier 7, by
  exact ((F.map identity).hom.commutes 7).trans ((F.map opposite).hom.commutes 7).symm⟩
private def augmentedPoint : F.obj A := (F.map chosen.inv).hom positive
private def ordinaryPoint : O := algebraMap ℚ O (-4)

private theorem augmented_read : augmentedLeg.hom augmentedPoint = positive.val := by
  have hi : F.map chosen.inv ≫ augmentedLeg = F.map (equalizerWeilι identity opposite) := by
    rw [← chosen_leg, ← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]
  exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hi) positive

private theorem ordinary_read : ordinaryLeg.hom ordinaryPoint = algebraMap ℚ W.carrier (-4) :=
  ordinaryLeg.hom.commutes (-4)

example : readCoords (augmentedLeg.hom augmentedPoint) = (7, 0) ∧
    readCoords (ordinaryLeg.hom (compare.hom augmentedPoint)) = (7, 0) := by
  have h := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom compare_leg) augmentedPoint
  have read : readCoords (augmentedLeg.hom augmentedPoint) = (7, 0) :=
    (congrArg readCoords augmented_read).trans rfl
  exact ⟨read, (congrArg readCoords h).trans read⟩

example : readCoords (ordinaryLeg.hom ordinaryPoint) = (-4, 0) ∧
    readCoords (augmentedLeg.hom ((inv compare).hom ordinaryPoint)) = (-4, 0) := by
  have hi : inv compare ≫ augmentedLeg = ordinaryLeg := by
    rw [← compare_leg, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have h := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hi) ordinaryPoint
  have read : readCoords (ordinaryLeg.hom ordinaryPoint) = (-4, 0) :=
    (congrArg readCoords ordinary_read).trans rfl
  exact ⟨read, (congrArg readCoords h).trans read⟩

/-- Both original equalizer legs exclude the nonzero infinitesimal. -/
example : epsilon ∉ Set.range ordinaryLeg.hom ∧ epsilon ∉ Set.range augmentedLeg.hom := by
  have notOrdinary : epsilon ∉ Set.range ordinaryLeg.hom := by
    rintro ⟨z, hz⟩
    have h := ordinary_condition z
    rw [hz] at h
    have hc := congrArg (fun x : W.carrier ↦ x.down.snd 0) h
    have hp : ((F.map identity).hom epsilon).down.snd 0 = 1 := by
      rw [show F.map identity = 𝟙 (F.obj W) from F.map_id W]
      rfl
    have hm : ((F.map opposite).hom epsilon).down.snd 0 = -1 := by
      change ((F.map (finiteSquareZeroMap ℚ negDirections)).hom epsilon).down.snd 0 = -1
      rw [finiteSquareZeroMap_apply, TrivSqZeroExt.snd_map]
      rfl
    exact (by decide : (1 : ℚ) ≠ -1) (hp.symm.trans (hc.trans hm))
  refine ⟨notOrdinary, ?_⟩
  rintro ⟨z, hz⟩
  exact notOrdinary ⟨compare.hom z,
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom compare_leg) z).trans hz⟩

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.EqualizerComparison
