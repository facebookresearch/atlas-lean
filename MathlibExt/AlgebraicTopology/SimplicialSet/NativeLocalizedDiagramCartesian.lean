/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHGeometricRealizationTerminal

/-!
# The existing localized source diagram tensor is cartesian

The descended pointwise projections satisfy the two projection formulas in terms of the actual
unitors and the terminal constant zero simplex. The cartesian structure uses the existing
monoidal data literally and the previously proved limit cones.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe v uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (unitDiagram rightUnitMap leftUnitMap)
open scoped CategoryTheory.Prod

namespace SSet.DerivedNativeRealizationTensor

/-- The first pointwise projection at the zero-simplex unit is the original right unitor. -/
theorem nativeDiagram_fst_unit (X : SimplicialObject SSet.{v}) :
    CartesianMonoidalCategory.fst X unitDiagram.{v} = rightUnitMap X :=
  (CartesianMonoidalCategory.fst_def X unitDiagram).trans
    (congrArg (fun k => (X ◁ k) ≫ (ρ_ X).hom)
      (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _))

/-- The second pointwise projection at the zero-simplex unit is the original left unitor. -/
theorem nativeDiagram_snd_unit (X : SimplicialObject SSet.{v}) :
    CartesianMonoidalCategory.snd unitDiagram.{v} X = leftUnitMap X :=
  (CartesianMonoidalCategory.snd_def unitDiagram X).trans
    (congrArg (fun k => (k ▷ X) ≫ (λ_ X).hom)
      (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _))

variable [ModelCategory SSet.{v}] [diagramWeak.{v}.IsMonoidal]
  {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{v} ⥤ D)
  [dl.IsLocalization diagramWeak]

local notation "E" => LocalizedDiagramTensor dl
local notation "L" => tensorLocalization dl
local notation "pFst" => nativeLocalizedDiagramFst dl
local notation "pSnd" => nativeLocalizedDiagramSnd dl
local notation "terminal" => nativeLocalizedTensorUnitIsTerminal dl

private theorem nativeLocalizedDiagram_fst_at_unit (A : E) :
    (pFst).app (A, 𝟙_ E) = (ρ_ A).hom := by
  let _ := Localization.essSurj (L) diagramWeak
  let X := (L).objPreimage A
  let e := (L).objObjPreimageIso A
  have hp := (nativeLocalizedDiagram_projections dl X unitDiagram).1
  rw [nativeDiagram_fst_unit, ← localized_diagram_rightUnitor dl X] at hp
  change (pFst).app ((L).obj X, 𝟙_ E) = (ρ_ ((L).obj X)).hom at hp
  have h := (pFst).naturality ((e.hom, 𝟙 (𝟙_ E)) : ((L).obj X, 𝟙_ E) ⟶ (A, 𝟙_ E))
  change (e.hom ⊗ₘ 𝟙 (𝟙_ E)) ≫ (pFst).app (A, 𝟙_ E) =
    (pFst).app ((L).obj X, 𝟙_ E) ≫ e.hom at h
  rw [tensorHom_id, hp] at h
  exact (cancel_epi (e.hom ▷ (𝟙_ E))).mp (h.trans (rightUnitor_naturality e.hom).symm)

private theorem nativeLocalizedDiagram_snd_at_unit (B : E) :
    (pSnd).app (𝟙_ E, B) = (λ_ B).hom := by
  let _ := Localization.essSurj (L) diagramWeak
  let Y := (L).objPreimage B
  let e := (L).objObjPreimageIso B
  have hp := (nativeLocalizedDiagram_projections dl unitDiagram Y).2
  rw [nativeDiagram_snd_unit, ← localized_diagram_leftUnitor dl Y] at hp
  change (pSnd).app (𝟙_ E, (L).obj Y) = (λ_ ((L).obj Y)).hom at hp
  have h := (pSnd).naturality ((𝟙 (𝟙_ E), e.hom) : (𝟙_ E, (L).obj Y) ⟶ (𝟙_ E, B))
  change (𝟙 (𝟙_ E) ⊗ₘ e.hom) ≫ (pSnd).app (𝟙_ E, B) =
    (pSnd).app (𝟙_ E, (L).obj Y) ≫ e.hom at h
  rw [id_tensorHom, hp] at h
  exact (cancel_epi ((𝟙_ E) ◁ e.hom)).mp (h.trans (leftUnitor_naturality e.hom).symm)

/-- The first descended projection is the terminal-map whiskering followed by the right unitor. -/
theorem nativeLocalizedDiagram_fst_def (A B : E) :
    (pFst).app (A, B) = A ◁ (terminal).from B ≫ (ρ_ A).hom := by
  have h := (pFst).naturality ((𝟙 A, (terminal).from B) : (A, B) ⟶ (A, 𝟙_ E))
  change (𝟙 A ⊗ₘ (terminal).from B) ≫ (pFst).app (A, 𝟙_ E) = (pFst).app (A, B) ≫ 𝟙 A at h
  rw [id_tensorHom, nativeLocalizedDiagram_fst_at_unit] at h
  exact (h.trans (Category.comp_id _)).symm

/-- The second descended projection is the terminal-map whiskering followed by the left unitor. -/
theorem nativeLocalizedDiagram_snd_def (A B : E) :
    (pSnd).app (A, B) = (terminal).from A ▷ B ≫ (λ_ B).hom := by
  have h := (pSnd).naturality (((terminal).from A, 𝟙 B) : (A, B) ⟶ (𝟙_ E, B))
  change ((terminal).from A ⊗ₘ 𝟙 B) ≫ (pSnd).app (𝟙_ E, B) = (pSnd).app (A, B) ≫ 𝟙 B at h
  rw [tensorHom_id, nativeLocalizedDiagram_snd_at_unit] at h
  exact (h.trans (Category.comp_id _)).symm

/-- The already localized native diagram tensor is cartesian, with its same monoidal data. -/
@[instance_reducible]
def nativeLocalizedDiagramCartesian : CartesianMonoidalCategory E where
  toMonoidalCategory := inferInstance
  isTerminalTensorUnit := terminal
  fst A B := (pFst).app (A, B)
  snd A B := (pSnd).app (A, B)
  fst_def := nativeLocalizedDiagram_fst_def dl
  snd_def := nativeLocalizedDiagram_snd_def dl
  tensorProductIsBinaryProduct := nativeLocalizedDiagramProductIsLimit dl

/-- This cartesian structure does not choose new tensor maps, associators, unit or unitors. -/
theorem nativeLocalizedDiagramCartesian_toMonoidal :
    (nativeLocalizedDiagramCartesian dl).toMonoidalCategory =
      (inferInstance : MonoidalCategory E) :=
  rfl

/-- The unit of this cartesian structure is the same literal constant zero-simplex image. -/
theorem nativeLocalizedDiagramCartesian_unit :
    letI := nativeLocalizedDiagramCartesian dl
    (𝟙_ E) = (L).obj unitDiagram.{v} := rfl

/-- Both cartesian projections are the original pointwise projections through the exact chart. -/
theorem nativeLocalizedDiagramCartesian_projections (X Y : SimplicialObject SSet.{v}) :
    letI := nativeLocalizedDiagramCartesian dl
    (CartesianMonoidalCategory.fst ((L).obj X) ((L).obj Y) =
      (diagramTensorChart dl X Y).hom ≫ (L).map (CartesianMonoidalCategory.fst X Y)) ∧
    (CartesianMonoidalCategory.snd ((L).obj X) ((L).obj Y) =
      (diagramTensorChart dl X Y).hom ≫ (L).map (CartesianMonoidalCategory.snd X Y)) :=
  nativeLocalizedDiagram_projections dl X Y

/-- The actual original localized diagram braiding, before adding the cartesian structure. -/
abbrev nativeLocalizedDiagramBraiding : BraidedCategory E := inferInstance

/-- The actual localized diagram braiding agrees with the cartesian braiding. -/
theorem nativeLocalizedDiagramCartesian_braiding :
    letI := nativeLocalizedDiagramCartesian dl
    nativeLocalizedDiagramBraiding dl =
      (BraidedCategory.ofCartesianMonoidalCategory : BraidedCategory E) := by
  let _ := nativeLocalizedDiagramCartesian dl
  exact Subsingleton.elim _ _

end SSet.DerivedNativeRealizationTensor
