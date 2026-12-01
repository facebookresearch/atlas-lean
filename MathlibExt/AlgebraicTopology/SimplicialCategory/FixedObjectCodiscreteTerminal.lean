/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CodiscreteEnrichment
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectHomMaps

/-!
# Terminal simplicial enrichment on fixed objects

For any object type `O`, the codiscrete enrichment is terminal in the category of simplicial
enrichments with those fixed objects. Its Hom objects are terminal simplicial sets, and the unique
fixed-object functor into it acts by their terminal maps. This also applies when `O` is empty.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.CodiscreteTerminal

variable (O : Type u)

/-- For an object type `O`, the codiscrete simplicial enrichment regarded as an object of the
category of fixed-object enrichments on `O`. -/
def object : FixedObjects O := by
  letI := CodiscreteEnrichment.enrichment O
  exact FixedObjects.of O

/-- For any `x,y : O`, the Hom object of the codiscrete fixed-object enrichment is the tensor unit
of simplicial sets. -/
theorem hom_object (x y : O) : hom (object O) x y = 𝟙_ SSet.{u} := rfl

variable {O}

/-- For a fixed-object enrichment `C` on `O`, the functor to the codiscrete enrichment on `O` that
acts by terminal maps on Hom objects. -/
def toTerminal (C : FixedObjects O) : C ⟶ object O :=
  ofHomMaps (fun x y => CartesianMonoidalCategory.toUnit (hom C x y))
    (fun _ => (CartesianMonoidalCategory.isTerminalTensorUnit : IsTerminal (𝟙_
      SSet.{u})).hom_ext _ _)
    (fun _ _ _ => (CartesianMonoidalCategory.isTerminalTensorUnit : IsTerminal (𝟙_
      SSet.{u})).hom_ext _ _)

/-- For a fixed-object enrichment `C` and labels `x,y`, the Hom map of its terminal functor is the
unique map from `hom C x y` to the simplicial tensor unit. -/
theorem toTerminal_homMap (C : FixedObjects O) (x y : O) :
    homMap (toTerminal C) x y = CartesianMonoidalCategory.toUnit (hom C x y) :=
  homMap_ofHomMaps _ _ _ _ _

/-- For a fixed-object enrichment `C` and label `x`, its terminal functor sends `vertex C x` to
`x`. -/
theorem toTerminal_vertex (C : FixedObjects O) (x : O) :
    (toTerminal C).val.obj (vertex C x) = x := map_vertex _ _

/-- For a fixed-object enrichment `C` and any fixed-object functor `f : C ⟶ object O`, one has `f
= toTerminal C`. -/
theorem toTerminal_unique (C : FixedObjects O) (f : C ⟶ object O) : f = toTerminal C := by
  apply homMaps_ext
  intro x y
  exact (CartesianMonoidalCategory.isTerminalTensorUnit : IsTerminal (𝟙_ SSet.{u})).hom_ext _ _

/-- For any object type `O`, the codiscrete enrichment is terminal among simplicial enrichments
with fixed objects `O`. -/
def isTerminal : IsTerminal (object O) := IsTerminal.ofUniqueHom toTerminal toTerminal_unique

/-- For any fixed-object functor `f : C ⟶ D`, `f ≫ toTerminal D = toTerminal C`. -/
theorem toTerminal_naturality {C D : FixedObjects O} (f : C ⟶ D) :
    f ≫ toTerminal D = toTerminal C := toTerminal_unique C _

end CategoryTheory.SimplicialEnrichment.FixedObjects.CodiscreteTerminal
