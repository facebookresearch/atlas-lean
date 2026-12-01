/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentVertices

/-!
# Lifting object and Hom universes

For an object type `C : Type v` enriched over `SSet.{u}`, lifting objects and Hom simplices with
`ULift` gives an enrichment over `SSet.{max u v w}`. Enriched functors act by lifting their object
and Hom maps. Vertices of the coherent nerve of the lifted category correspond bijectively to
objects of `C`, naturally for these functors.
-/

noncomputable section
universe u v w
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.SimplicialEnrichment
variable (C : Type v) [EnrichedCategory SSet.{u} C]

/-- For `C : Type v` enriched over `SSet.{u}`, lift objects to `ULift.{max u w} C` and Hom
simplices to give an enrichment over `SSet.{max u v w}`. -/
@[instance_reducible]
def liftedEnrichment : EnrichedCategory SSet.{max u v w} (ULift.{max u w} C) where
  Hom x y := SSet.uliftFunctor.{max v w, u}.obj (x.down ⟶[SSet.{u}] y.down)
  id x := {
    app n := ↾fun _ => ULift.up ((eId SSet.{u} x.down).app n PUnit.unit)
    naturality n m f := by
      ext a
      apply ULift.ext
      exact congr($((eId SSet.{u} x.down).naturality f) PUnit.unit) }
  comp x y z := {
    app n := ↾fun a => ULift.up ((eComp SSet.{u} x.down y.down z.down).app n (a.1.down, a.2.down))
    naturality n m f := by
      ext a
      apply ULift.ext
      exact congr($((eComp SSet.{u} x.down y.down z.down).naturality f) (a.1.down, a.2.down)) }
  id_comp x y := by
    ext n a
    apply ULift.ext
    exact congr($(e_id_comp SSet.{u} x.down y.down).app n a.down)
  comp_id x y := by
    ext n a
    apply ULift.ext
    exact congr($(e_comp_id SSet.{u} x.down y.down).app n a.down)
  assoc a b c d := by
    ext n p
    apply ULift.ext
    exact congr($(e_assoc SSet.{u} a.down b.down c.down d.down).app n
      (p.1.down, p.2.1.down, p.2.2.down))

/-- For `C : Type v` enriched over `SSet.{u}`, the bundled lifted simplicial category with object
and Hom universes `max u v w`. -/
def liftedCarrier : Carrier.{max u v w} := by
  letI := liftedEnrichment.{u, v, w} C
  exact SimplicialEnrichment.of (ULift.{max u w} C)

variable {C} {D : Type v} [EnrichedCategory SSet.{u} D]

/-- For an enriched functor `F : C ⟶ D` over `SSet.{u}`, with object types in `Type v`, the
enriched functor between their common-universe lifts obtained by lifting its object and Hom
maps. -/
def liftedMap (F : EnrichedFunctor SSet.{u} C D) : liftedCarrier.{u, v,
  w} C ⟶ liftedCarrier.{u, v, w} D where
  obj x := ULift.up (F.obj x.down)
  map x y := {
    app n := ↾fun a => ULift.up ((F.map x.down y.down).app n a.down)
    naturality n m f := by
      ext a
      apply ULift.ext
      exact congr($((F.map x.down y.down).naturality f) a.down) }
  map_id x := by
    ext n a
    apply ULift.ext
    exact congr($(F.map_id x.down).app n PUnit.unit)
  map_comp x y z := by
    ext n a
    apply ULift.ext
    exact congr($(F.map_comp x.down y.down z.down).app n (a.1.down, a.2.down))

/-- For an enriched functor `F : C ⟶ D` and object `x`, its lifted map sends `ULift.up x` to
`ULift.up (F.obj x)`. -/
theorem liftedMap_obj_up (F : EnrichedFunctor SSet.{u} C D) (x : C) :
    (liftedMap.{u, v, w} F).obj (ULift.up x) = ULift.up (F.obj x) := rfl

/-- For an enriched functor `F : C ⟶ D`, objects `x,y` and degree-`n` Hom simplex `a`, the image
of `ULift.up a` under the lifted Hom map unwraps to `(F.map x y).app n a`. -/
theorem liftedMap_hom_up (F : EnrichedFunctor SSet.{u} C D) (x y : C) (n : SimplexCategoryᵒᵖ)
    (a : (x ⟶[SSet.{u}] y).obj n) :
    (((liftedMap.{u, v, w} F).map (ULift.up x) (ULift.up y)).app n (ULift.up a)).down =
      (F.map x y).app n a := rfl

/-- For `C : Type v` enriched over `SSet.{u}`, zero simplices of the coherent nerve of its
common-universe lift correspond bijectively to objects of `C`. -/
def originalVerticesEquiv (C : Type v) [EnrichedCategory SSet.{u} C] :
    CoherentSimplexIn (liftedCarrier.{u, v, w} C) ⦋0⦌ ≃ C :=
  (verticesEquiv (liftedCarrier C)).trans Equiv.ulift

/-- For an enriched functor `F : C ⟶ D` and zero simplex `σ` of the coherent nerve of the lift of
`C`, the object associated to its image under the lifted coherent nerve equals `F.obj` applied
to the object associated to `σ`. -/
theorem originalVerticesEquiv_map (F : EnrichedFunctor SSet.{u} C D)
    (σ : CoherentSimplexIn (liftedCarrier.{u, v, w} C) ⦋0⦌) :
    originalVerticesEquiv D ((coherentNerveFunctor.map (liftedMap F)).app (op ⦋0⦌) σ) =
      F.obj (originalVerticesEquiv C σ) := rfl

end CategoryTheory.SimplicialEnrichment
