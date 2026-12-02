/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarGroupoidCompletionFunctor
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectHomMaps

/-!
# Groupoid completion with fixed objects

Degreewise groupoid completion defines a functor on simplicial enrichments with any fixed object
type `O`. Its enriched maps and completion unit fix every label, and the unit is a natural
transformation from the identity functor to completion.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment.ScalarGroupoidCompletion
open FixedObjects

variable {O : Type u}

/-- For a simplicial enrichment `C` with fixed objects `O`, its degreewise groupoid completion
regarded as a fixed-object enrichment on `O`. -/
def fixedObject (C : FixedObjects O) : FixedObjects O := ⟨object C.val, C.property⟩

/-- For a fixed-object enriched functor `F : C ⟶ D`, its induced fixed-object functor between the
degreewise groupoid completions. -/
def fixedMap {C D : FixedObjects O} (F : C ⟶ D) : fixedObject C ⟶ fixedObject D := by
  refine ⟨map F.val, ?_⟩
  apply IsHomLift.of_fac' forgetObjects (𝟙 O) (map F.val) (fixedObject C).property
    (fixedObject D).property
  have : forgetObjects.IsHomLift (𝟙 O) F.val := F.property
  have h := IsHomLift.fac' forgetObjects (𝟙 O) F.val
  exact h

/-- For a fixed-object enrichment `C`, the completion unit as a fixed-object enriched map `C ⟶
fixedObject C`. -/
def fixedUnit (C : FixedObjects O) : C ⟶ fixedObject C := by
  rcases C with ⟨C, hC⟩
  cases hC
  refine ⟨unit C, ?_⟩
  apply IsHomLift.of_fac' forgetObjects (𝟙 _) (unit C) rfl rfl
  ext x
  rfl

/-- For a fixed-object enriched functor `F`, the enriched functor underlying `fixedMap F` equals
`map F.val`. -/
theorem fixedMap_val {C D : FixedObjects O} (F : C ⟶ D) : (fixedMap F).val = map F.val := rfl

/-- For a fixed-object enrichment `C`, the enriched functor underlying `fixedUnit C` equals the
completion unit `unit C.val`. -/
theorem fixedUnit_val (C : FixedObjects O) : (fixedUnit C).val = unit C.val := by
  rcases C with ⟨C, hC⟩
  cases hC
  rfl

/-- For a fixed-object enrichment `C`, completion sends its identity to the identity on
`fixedObject C`. -/
theorem fixedMap_id (C : FixedObjects O) : fixedMap (𝟙 C) = 𝟙 (fixedObject C) := by
  apply Functor.Fiber.hom_ext
  exact map_id C.val

/-- For composable fixed-object enriched functors `F,G`, `fixedMap (F ≫ G) = fixedMap F ≫ fixedMap
G`. -/
theorem fixedMap_comp {C D E : FixedObjects O} (F : C ⟶ D) (G : D ⟶ E) :
    fixedMap (F ≫ G) = fixedMap F ≫ fixedMap G := by
  apply Functor.Fiber.hom_ext
  exact map_comp F.val G.val

/-- For any object type `O`, the degreewise groupoid completion functor on simplicial enrichments
with fixed objects `O`. -/
def fixedFunctor : FixedObjects O ⥤ FixedObjects O where
  obj := fixedObject
  map := fixedMap
  map_id := fixedMap_id
  map_comp := fixedMap_comp

/-- For a fixed-object enriched functor `F : C ⟶ D`, the completion unit satisfies `fixedUnit C ≫
fixedMap F = F ≫ fixedUnit D`. -/
theorem fixedUnit_naturality {C D : FixedObjects O} (F : C ⟶ D) :
    fixedUnit C ≫ fixedMap F = F ≫ fixedUnit D := by
  apply Functor.Fiber.hom_ext
  exact (congrArg (fun m => m ≫ map F.val) (fixedUnit_val C)).trans
    ((unit_naturality F.val).trans (congrArg (fun m => F.val ≫ m) (fixedUnit_val D)).symm)

/-- For any object type `O`, the natural transformation from the identity on fixed-object
enrichments to their degreewise groupoid completion, with components `fixedUnit`. -/
def fixedNaturalUnit : 𝟭 (FixedObjects O) ⟶ fixedFunctor where
  app := fixedUnit
  naturality _ _ F := (fixedUnit_naturality F).symm

end CategoryTheory.SimplicialEnrichment.ScalarGroupoidCompletion
