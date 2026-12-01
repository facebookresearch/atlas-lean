/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjects

/-!
# Reindexing a simplicial category along objects

For a simplicial category `D` and a function `a : O → D`, reindex its enrichment on the object set
`O`, with Hom simplicial sets `D(a x, a y)`. Projection has object function `a` and identity Hom
maps. Every enriched functor factors through the target reindexed along its object function.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.CarrierReindexing

variable {O : Type u}

/--
For `D : Carrier.{u}` and `a : O → D`, the simplicial enrichment on `O` with Hom simplicial sets
`D(a x, a y)`.
-/
@[instance_reducible]
def enrichment (D : Carrier.{u}) (a : O → D) : EnrichedCategory SSet.{u} O where
  Hom x y := a x ⟶[SSet.{u}] a y
  id x := eId SSet.{u} (a x)
  comp x y z := eComp SSet.{u} (a x) (a y) (a z)
  id_comp x y := e_id_comp SSet.{u} (a x) (a y)
  comp_id x y := e_comp_id SSet.{u} (a x) (a y)
  assoc w x y z := e_assoc SSet.{u} (a w) (a x) (a y) (a z)

/--
For `D : Carrier.{u}` and `a : O → D`, bundle the reindexed enrichment as a simplicial category
labelled by `O`.
-/
def object (D : Carrier.{u}) (a : O → D) : FixedObjects O := by
  let _ : EnrichedCategory SSet.{u} O := enrichment D a
  exact FixedObjects.of O

/--
For `x : O`, the vertex labelled by `x` in the reindexed target is the object `x` itself.
-/
theorem object_vertex (D : Carrier.{u}) (a : O → D) (x : O) :
    FixedObjects.vertex (object D a) x = x := rfl

/--
For `x y : O`, the reindexed Hom simplicial set is `a x ⟶[SSet.{u}] a y`.
-/
theorem object_hom (D : Carrier.{u}) (a : O → D) (x y : O) :
    FixedObjects.hom (object D a) x y = (a x ⟶[SSet.{u}] a y) := rfl

/--
The enriched projection from the reindexed target to `D`, with object function `a` and identity Hom
maps.
-/
def toTarget (D : Carrier.{u}) (a : O → D) : (object D a).val ⟶ D where
  obj := a
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} (a x) (a y) (a z) =
      eComp SSet.{u} (a x) (a y) (a z) ≫ 𝟙 _
    simp

/--
For `x : O`, the object function of `toTarget D a` sends `x` to `a x`.
-/
theorem toTarget_obj (D : Carrier.{u}) (a : O → D) (x : O) : (toTarget D a).obj x = a x := rfl

/--
For `x y : O`, the Hom map of `toTarget D a` is the identity of `a x ⟶[SSet.{u}] a y`.
-/
theorem toTarget_map (D : Carrier.{u}) (a : O → D) (x y : O) :
    (toTarget D a).map x y = 𝟙 (a x ⟶[SSet.{u}] a y) := rfl

/--
For a simplicial category `C`, regard `C` as a labelled category with label type its object type and
identity labelling.
-/
abbrev source (C : Carrier.{u}) : FixedObjects (C : Type u) := ⟨C, rfl⟩

/--
For `F : C ⟶ D`, the fixed-label map from `source C` to the enrichment of `D` reindexed along
`F.obj`.
-/
def fixedPart {C D : Carrier.{u}} (F : C ⟶ D) : source C ⟶ object D F.obj := by
  let G : EnrichedFunctor SSet.{u} C (object D F.obj).val :=
    { obj x := x
      map x y := F.map x y
      map_id x := F.map_id x
      map_comp x y z := F.map_comp x y z }
  refine ⟨G, ?_⟩
  apply IsHomLift.of_fac' forgetObjects (𝟙 (C : Type u)) G rfl (object D F.obj).property
  ext x
  rfl

/--
For `x : C`, the object function of `fixedPart F` is the identity.
-/
theorem fixedPart_obj {C D : Carrier.{u}} (F : C ⟶ D) (x : C) : (fixedPart F).val.obj x = x := rfl

/--
For `x y : C`, the Hom map of `fixedPart F` equals `F.map x y`.
-/
theorem fixedPart_homMap {C D : Carrier.{u}} (F : C ⟶ D) (x y : C) :
    FixedObjects.homMap (fixedPart F) x y = F.map x y := by
  change F.map x y ≫ eqToHom _ = F.map x y
  simp

/--
For an enriched functor `F : C ⟶ D`, its fixed-label part followed by `toTarget D F.obj` is `F`.
-/
theorem factorization {C D : Carrier.{u}} (F : C ⟶ D) :
    (fixedPart F).val ≫ toTarget D F.obj = F := by
  apply EnrichedFunctor.ext SSet.{u} (F := (fixedPart F).val ≫ toTarget D F.obj) (G := F)
    (fun _ => rfl)
  intro x y
  change F.map x y ≫ 𝟙 _ = F.map x y
  simp


end CategoryTheory.SimplicialEnrichment.CarrierReindexing
