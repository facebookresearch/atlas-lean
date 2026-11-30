/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.AdjunctionExtraDegeneracy
public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedChainHomotopy

/-!
# Coefficient naturality of the adjunction bar contraction

Actual maps of augmentation targets induce maps of the same comonadic bar. The adjunction
unit, every extra-degeneracy operator, and the resulting simplicial section commute with
these maps after the right adjoint. The augmentation-section projector is consequently
natural, and normalization retains both that equation and the native contraction.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial

universe uC vC uD vD

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {L : D ⥤ C} {U : C ⥤ D} (adj : L ⊣ U)

/-- The actual augmented comonadic bar after the right adjoint. -/
abbrev mappedResolutionBar (M : C) : SimplicialObject.Augmented D :=
  ((SimplicialObject.Augmented.whiskering C D).obj U).obj
    (Comonad.resolutionAugmented adj.toComonad M)

/-- The actual bar map of a coefficient morphism, after the right adjoint. -/
abbrev mappedResolutionBarMap {M N : C} (f : M ⟶ N) :
    mappedResolutionBar adj M ⟶ mappedResolutionBar adj N :=
  ((SimplicialObject.Augmented.whiskering C D).obj U).map
    (Comonad.resolutionHom adj.toComonad f)

/-- The augmentation section intertwines the actual coefficient map in degree zero. -/
@[reassoc]
theorem resolutionExtraDegeneracy_s'_naturality {M N : C} (f : M ⟶ N) :
    (resolutionExtraDegeneracy adj M).s' ≫
        (mappedResolutionBarMap adj f).left.app (op ⦋0⦌) =
      U.map f ≫ (resolutionExtraDegeneracy adj N).s' := by
  change adj.unit.app (U.obj M) ≫
    U.map ((Comonad.resolutionHom adj.toComonad f).left.app (op ⦋0⦌)) =
      U.map f ≫ adj.unit.app (U.obj N)
  rw [Comonad.resolutionHom_left_app]
  exact adj.unit_naturality (U.map f)

/-- Every extra-degeneracy operator intertwines the actual coefficient bar maps. -/
@[reassoc]
theorem resolutionExtraDegeneracy_s_naturality {M N : C} (f : M ⟶ N) (n : ℕ) :
    (resolutionExtraDegeneracy adj M).s n ≫
        (mappedResolutionBarMap adj f).left.app (op ⦋n + 1⦌) =
      (mappedResolutionBarMap adj f).left.app (op ⦋n⦌) ≫
        (resolutionExtraDegeneracy adj N).s n := by
  rw [resolutionExtraDegeneracy_s, resolutionExtraDegeneracy_s]
  change powerUnitInsertion adj n M ≫
    U.map ((Comonad.resolutionHom adj.toComonad f).left.app (op ⦋n + 1⦌)) =
      U.map ((Comonad.resolutionHom adj.toComonad f).left.app (op ⦋n⦌)) ≫
        powerUnitInsertion adj n N
  rw [Comonad.resolutionHom_left_app, Comonad.resolutionHom_left_app]
  exact powerUnitInsertion_naturality adj n f

/-- The whole simplicial section is natural in the augmentation target. -/
@[reassoc]
theorem resolutionExtraDegeneracy_section_naturality {M N : C} (f : M ⟶ N) :
    (SimplicialObject.const D).map (U.map f) ≫
        (resolutionExtraDegeneracy adj N).section_ =
      (resolutionExtraDegeneracy adj M).section_ ≫ (mappedResolutionBarMap adj f).left := by
  apply NatTrans.ext
  funext Δ
  let φ := mappedResolutionBarMap adj f
  let d := (SimplexCategory.isTerminalZero.from Δ.unop).op
  have hn := φ.left.naturality d
  have hs := resolutionExtraDegeneracy_s'_naturality adj f
  change U.map f ≫ ((resolutionExtraDegeneracy adj N).s' ≫
      (mappedResolutionBar adj N).left.map d) =
    ((resolutionExtraDegeneracy adj M).s' ≫ (mappedResolutionBar adj M).left.map d) ≫
      φ.left.app Δ
  calc
    _ = ((resolutionExtraDegeneracy adj M).s' ≫ φ.left.app (op ⦋0⦌)) ≫
        (mappedResolutionBar adj N).left.map d := by
      have hComp := congrArg
        (fun k : U.obj M ⟶ (mappedResolutionBar adj N).left.obj (op ⦋0⦌) =>
          k ≫ (mappedResolutionBar adj N).left.map d) hs.symm
      exact (Category.assoc (U.map f) (resolutionExtraDegeneracy adj N).s'
        ((mappedResolutionBar adj N).left.map d)).symm.trans hComp
    _ = (resolutionExtraDegeneracy adj M).s' ≫
        ((mappedResolutionBar adj M).left.map d ≫ φ.left.app Δ) := by
      rw [Category.assoc, ← hn]
    _ = _ := (Category.assoc _ _ _).symm

/-- The actual simplicial augmentation-section projector after the right adjoint. -/
def resolutionSectionProjector (M : C) :
    (mappedResolutionBar adj M).left ⟶ (mappedResolutionBar adj M).left :=
  (mappedResolutionBar adj M).hom ≫ (resolutionExtraDegeneracy adj M).section_

/-- The augmentation-section projector commutes with actual coefficient maps. -/
@[reassoc]
theorem resolutionSectionProjector_naturality {M N : C} (f : M ⟶ N) :
    (mappedResolutionBarMap adj f).left ≫ resolutionSectionProjector adj N =
      resolutionSectionProjector adj M ≫ (mappedResolutionBarMap adj f).left := by
  have hw : (mappedResolutionBarMap adj f).left ≫ (mappedResolutionBar adj N).hom =
      (mappedResolutionBar adj M).hom ≫ (SimplicialObject.const D).map (U.map f) :=
    (mappedResolutionBarMap adj f).w
  have hs := resolutionExtraDegeneracy_section_naturality adj f
  change (mappedResolutionBarMap adj f).left ≫
      ((mappedResolutionBar adj N).hom ≫ (resolutionExtraDegeneracy adj N).section_) = _
  calc
    _ = ((mappedResolutionBarMap adj f).left ≫ (mappedResolutionBar adj N).hom) ≫
        (resolutionExtraDegeneracy adj N).section_ := (Category.assoc _ _ _).symm
    _ = ((mappedResolutionBar adj M).hom ≫ (SimplicialObject.const D).map (U.map f)) ≫
        (resolutionExtraDegeneracy adj N).section_ :=
      congrArg (fun k => k ≫ (resolutionExtraDegeneracy adj N).section_) hw
    _ = (mappedResolutionBar adj M).hom ≫
        ((SimplicialObject.const D).map (U.map f) ≫
          (resolutionExtraDegeneracy adj N).section_) := Category.assoc _ _ _
    _ = (mappedResolutionBar adj M).hom ≫
        ((resolutionExtraDegeneracy adj M).section_ ≫ (mappedResolutionBarMap adj f).left) :=
      congrArg (fun k => (mappedResolutionBar adj M).hom ≫ k) hs
    _ = _ := (Category.assoc _ _ _).symm

section Normalization

variable [Abelian D]

/-- Moore normalization of the actual augmentation-section projector. -/
def normalizedResolutionSectionProjector (M : C) :
    (normalizedMooreComplex D).obj (mappedResolutionBar adj M).left ⟶
      (normalizedMooreComplex D).obj (mappedResolutionBar adj M).left :=
  (normalizedMooreComplex D).map (resolutionSectionProjector adj M)

/-- The normalized projector retains actual coefficient naturality. -/
@[reassoc]
theorem normalizedResolutionSectionProjector_naturality {M N : C} (f : M ⟶ N) :
    (normalizedMooreComplex D).map (mappedResolutionBarMap adj f).left ≫
        normalizedResolutionSectionProjector adj N =
      normalizedResolutionSectionProjector adj M ≫
        (normalizedMooreComplex D).map (mappedResolutionBarMap adj f).left := by
  rw [normalizedResolutionSectionProjector, normalizedResolutionSectionProjector,
    ← (normalizedMooreComplex D).map_comp, ← (normalizedMooreComplex D).map_comp]
  exact congrArg (normalizedMooreComplex D).map (resolutionSectionProjector_naturality adj f)

/-- The normalized projector contracts to the identity after the right adjoint, in the
category where the extra degeneracy is actually available. -/
def normalizedResolutionContraction (M : C) :
    _root_.Homotopy (normalizedResolutionSectionProjector adj M)
      (𝟙 ((normalizedMooreComplex D).obj (mappedResolutionBar adj M).left)) :=
  ((resolutionExtraDegeneracy adj M).homotopy.toNormalizedChainHomotopy).trans
    (_root_.Homotopy.ofEq ((normalizedMooreComplex D).map_id _))

/-- The normalized projector and identity induce the same homology map in every degree. -/
theorem normalizedResolutionSectionProjector_homologyMap (M : C) (n : ℕ) :
    HomologicalComplex.homologyMap (normalizedResolutionSectionProjector adj M) n = 𝟙 _ := by
  simpa only [HomologicalComplex.homologyMap_id] using
    (normalizedResolutionContraction adj M).homologyMap_eq n

end Normalization

end CategoryTheory.Adjunction

end
