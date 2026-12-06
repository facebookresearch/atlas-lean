/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.CoreducedPresheafEquivalence
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Colimits of coreduced affine presheaves

Extend a reduced-stage colimit and precompose its cocone legs with the shape units
of the diagram objects. This is an ambient colimit: extension is precomposition,
which preserves pointwise colimits. Thus ambient colimits of coreduced presheaves
are coreduced, and their maps out are the descents of the extended cocone.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace SyntheticDifferentialGeometry.Affine

universe w u v

variable {J : Type u} [Category.{v} J] (D : J ⥤ CoreducedPresheaf.{w})

local notation "F" => (D ⋙ shapeMonad.fixedPointInclusion)
local notation "G" => (D ⋙ restrictCoreduced)

/-- The units identify the ambient diagram with its restriction followed by extension. -/
def unitDiagramIso : F ≅ G ⋙ extendFromReduced :=
  NatIso.ofComponents (fun j ↦ fixedUnitIso (D.obj j)) (by
    intro j k f
    exact shapeUnit.naturality (D.map f).hom)

/-- Extend a reduced-stage cocone, with each leg preceded by the shape unit. -/
def extendReducedCocone (c : Cocone G) : Cocone F :=
  (Cocone.precompose (unitDiagramIso D).hom).obj (extendFromReduced.mapCocone c)

/-- Each leg at an affine stage first applies the quotient unit, then the reduced leg. -/
theorem extendReducedCocone_ι_app (c : Cocone G) (j : J) (U : Locusᵒᵖ) :
    ((extendReducedCocone D c).ι.app j).app U =
      (shapeUnit.app (D.obj j).obj).app U ≫
        (c.ι.app j).app ((CommAlgCat.reductionReflector ℝ).op.op.obj U) := by rfl

variable [HasColimitsOfShape J (Type w)]

/-- Extension of a limiting reduced-stage cocone is limiting in the ambient category. -/
def isColimit_extendReducedCocone (c : Cocone G) (hc : IsColimit c) :
    IsColimit (extendReducedCocone D c) :=
  (IsColimit.precomposeHomEquiv (unitDiagramIso D) _).symm
    (isColimitOfPreserves extendFromReduced hc)

/-- An ambient colimit of a coreduced diagram is coreduced, for any choice of colimit. -/
theorem isIso_shapeUnit_of_isColimit (c : Cocone F) (hc : IsColimit c) :
    IsIso (shapeUnit.app c.pt) := by
  let d := colimit.cocone G
  let hd := isColimit_extendReducedCocone D d (colimit.isColimit G)
  exact (isIso_shapeUnit_iff_mem_essImage c.pt).2
    ⟨d.pt, ⟨(hc.coconePointUniqueUpToIso hd).symm⟩⟩

/-- The canonical ambient colimit is the extension of the actual reduced-stage colimit. -/
def colimitIsoExtendReduced : colimit F ≅ extendFromReduced.obj (colimit G) :=
  (colimit.isColimit F).coconePointUniqueUpToIso
    (isColimit_extendReducedCocone D (colimit.cocone G) (colimit.isColimit G))

/-- The canonical comparison sends each ambient colimit leg to the extended reduced leg. -/
@[reassoc]
theorem colimit_ι_comp_colimitIsoExtendReduced (j : J) :
    colimit.ι F j ≫ (colimitIsoExtendReduced D).hom =
      (extendReducedCocone D (colimit.cocone G)).ι.app j :=
  (colimit.isColimit F).comp_coconePointUniqueUpToIso_hom _ j

/-- Under the canonical comparison, any ambient descent is the descent from the
extended reduced-stage colimit. -/
theorem colimitIsoExtendReduced_hom_desc (c : Cocone F) :
    (colimitIsoExtendReduced D).hom ≫
      (isColimit_extendReducedCocone D (colimit.cocone G) (colimit.isColimit G)).desc c =
        colimit.desc F c := by
  exact (colimit.isColimit F).coconePointUniqueUpToIso_hom_desc
    (isColimit_extendReducedCocone D (colimit.cocone G) (colimit.isColimit G))

/-- The extended reduced colimit, with its coreduced witness and the same ambient legs. -/
def coreducedColimitCocone : Cocone D where
  pt := extendCoreduced.obj (colimit G)
  ι :=
    { app := fun j ↦ ObjectProperty.homMk ((extendReducedCocone D (colimit.cocone G)).ι.app j)
      naturality := fun i j f ↦ by
        apply ObjectProperty.hom_ext
        exact (extendReducedCocone D (colimit.cocone G)).ι.naturality f }

/-- The extended cocone is also limiting among coreduced presheaves. -/
def isColimit_coreducedColimitCocone : IsColimit (coreducedColimitCocone D) := by
  let hd := isColimit_extendReducedCocone D (colimit.cocone G) (colimit.isColimit G)
  refine
    { desc := fun c ↦ ObjectProperty.homMk (hd.desc (shapeMonad.fixedPointInclusion.mapCocone c))
      fac := fun c j ↦ ?_
      uniq := fun c m hm ↦ ?_ }
  · apply ObjectProperty.hom_ext
    exact hd.fac _ j
  · apply ObjectProperty.hom_ext
    exact hd.uniq (shapeMonad.fixedPointInclusion.mapCocone c) m.hom
      (fun j ↦ congrArg (fun f ↦ f.hom) (hm j))

end SyntheticDifferentialGeometry.Affine
