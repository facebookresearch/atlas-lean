/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectColimitCocone
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectColimitInterpretation

/-!
# Colimits on a fixed set of object labels

For `F : J ⥤ FixedObjects O`, with `O : Type u` and indexing objects small in universe `u`, the
presentation of stage Hom generators and diagram relations is a colimit of `F`. Its universal map
evaluates generators by the cocone Hom maps and is unique among fixed-label enriched functors
factoring the cocone. The indexing morphism universe is unrestricted.
-/

noncomputable section
universe u v w
open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.DiagramPresentation

variable {O : Type u} {J : Type v} [Category.{w} J] [Small.{u} J]
  (F : J ⥤ FixedObjects O)

/--
For a cocone `s` over `F`, the enriched functor from the diagram presentation to `s.pt` induced by
its interpretation of the stage Hom generators.
-/
def desc (s : Cocone F) : object F ⟶ s.pt :=
  Presentations.extend (quiver F) (relations F) s.pt (interpretation F s).map
    (interpretation_relations F s)

/--
For a cocone `s` and labels `x y : O`, composing the presentation generator with the Hom map of
`desc F s` gives the generator interpretation in `s.pt`.
-/
theorem generator_desc (s : Cocone F) (x y : O) :
    Presentations.generator (quiver F) (relations F) x y ≫ homMap (desc F s) x y =
      (interpretation F s).map x y :=
  Presentations.generator_extend (quiver F) (relations F) s.pt
    (interpretation F s).map (interpretation_relations F s) x y

/--
For a cocone `s` and label `a : O`, the universal map sends `a` to `vertex s.pt a`.
-/
@[simp]
theorem desc_obj (s : Cocone F) (a : O) : (desc F s).val.obj a = vertex s.pt a := rfl

/--
For a cocone `s` and stage `j`, composing the stage injection with `desc F s` gives `s.ι.app j`.
-/
theorem desc_fac (s : Cocone F) (j : J) : injection F j ≫ desc F s = s.ι.app j := by
  apply homMaps_ext
  intro x y
  rw [homMap_comp, homMap_injection]
  change (stageHom F j x y ≫ Presentations.generator (quiver F) (relations F) x y) ≫
    homMap (desc F s) x y = homMap (s.ι.app j) x y
  rw [Category.assoc, generator_desc]
  exact stage_interpretation F s j x y

/--
If a fixed-label enriched map `d` factors every cocone leg through the stage injections, then `d =
desc F s`.
-/
theorem desc_uniq (s : Cocone F) (d : object F ⟶ s.pt)
    (hd : ∀ j, injection F j ≫ d = s.ι.app j) : d = desc F s := by
  apply Presentations.generators_ext (quiver F) (relations F)
  intro x y
  apply Sigma.hom_ext
  intro j
  change stageHom F j x y ≫
      (Presentations.generator (quiver F) (relations F) x y ≫ homMap d x y) =
    stageHom F j x y ≫
      (Presentations.generator (quiver F) (relations F) x y ≫ homMap (desc F s) x y)
  have h := congrArg (fun f : F.obj j ⟶ s.pt => homMap f x y) (hd j)
  have hf := congrArg (fun f : F.obj j ⟶ s.pt => homMap f x y) (desc_fac F s j)
  rw [homMap_comp, homMap_injection] at h hf
  exact (Category.assoc _ _ _).symm.trans ((h.trans hf.symm).trans (Category.assoc _ _ _))

/--
The presentation cocone `cocone F` satisfies the colimit universal property in `FixedObjects O`.
-/
def isColimit : IsColimit (cocone F) where
  desc := desc F
  fac := desc_fac F
  uniq := desc_uniq F

/--
For `O : Type u` and a category `J` whose objects are small in universe `u`, `FixedObjects O` has
colimits of shape `J`, with no restriction on its morphism universe.
-/
instance hasColimitsOfShape : HasColimitsOfShape J (FixedObjects O) where
  has_colimit F := HasColimit.mk ⟨cocone F, isColimit F⟩

end CategoryTheory.SimplicialEnrichment.FixedObjects.DiagramPresentation
