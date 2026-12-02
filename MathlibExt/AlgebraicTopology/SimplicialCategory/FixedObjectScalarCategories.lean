/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectHomLaws
import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarCategory

/-!
# Categories of Hom simplices on fixed objects

For a simplicial enrichment `C` on an object type `O`, evaluation in a simplex degree gives a
category on `O`: its arrows are the simplices of the Hom objects in that degree. Simplicial
operators and fixed-object enriched functors induce identity-on-objects functors between these
categories, and their Hom actions commute.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.SimplicialEnrichment.FixedObjects

variable {O : Type u}

/-- For a fixed-object enrichment `C` on `O` and degree `q`, the category on `O` with arrows from
`x` to `y` given by the degree-`q` simplices of `hom C x y`, and identities and composition
evaluated in degree `q`. -/
@[instance_reducible]
def scalarCategory (C : FixedObjects O) (q : SimplexCategoryᵒᵖ) : Category.{u} O where
  Hom x y := (hom C x y).obj q
  id x := (identityMap C x).app q PUnit.unit
  comp {x y z} a b := (compositionMap C x y z).app q (a, b)
  id_comp {x y} a :=
    @Category.id_comp (SSet.ScalarObject C.val q) inferInstance ⟨vertex C x⟩ ⟨vertex C y⟩ a
  comp_id {x y} a :=
    @Category.comp_id (SSet.ScalarObject C.val q) inferInstance ⟨vertex C x⟩ ⟨vertex C y⟩ a
  assoc {w x y z} a b c :=
    @Category.assoc (SSet.ScalarObject C.val q) inferInstance
      ⟨vertex C w⟩ ⟨vertex C x⟩ ⟨vertex C y⟩ ⟨vertex C z⟩ a b c

/-- For a fixed-object enrichment `C` and simplex operator `f : q ⟶ r`, the identity-on-objects
functor on `O` whose arrow maps are the degree maps of the Hom simplicial sets. -/
def scalarOperator (C : FixedObjects O) {q r : SimplexCategoryᵒᵖ} (f : q ⟶ r) :
    @Functor O (scalarCategory C q) O (scalarCategory C r) :=
  @Functor.mk O (scalarCategory C q) O (scalarCategory C r) (fun x => x)
    (fun {x y} a => (hom C x y).map f a)
    (fun x => (SSet.scalarOperator (C := C.val) f).map_id ⟨vertex C x⟩)
    (fun {x y z} a b => (SSet.scalarOperator (C := C.val) f).map_comp
      (X := ⟨vertex C x⟩) (Y := ⟨vertex C y⟩) (Z := ⟨vertex C z⟩) a b)

/-- For a fixed-object enriched functor `F : C ⟶ D` and degree `q`, the identity-on-objects
functor with arrow action `(homMap F x y).app q`. -/
def scalarFunctor {C D : FixedObjects O} (F : C ⟶ D) (q : SimplexCategoryᵒᵖ) :
    @Functor O (scalarCategory C q) O (scalarCategory D q) :=
  @Functor.mk O (scalarCategory C q) O (scalarCategory D q) (fun x => x)
    (fun {x y} a => (homMap F x y).app q a)
    (fun x => congr($(identityMap_homMap F x).app q PUnit.unit))
    (fun {x y z} a b => congr($(compositionMap_homMap F x y z).app q (a, b)))

/-- For a fixed-object enriched functor `F : C ⟶ D`, simplex operator `f : q ⟶ r`, labels `x,y`
and a degree-`q` Hom simplex `a`, applying the Hom map of `F` after `f` equals applying `f`
after the Hom map of `F`. -/
theorem scalarFunctor_operator {C D : FixedObjects O} (F : C ⟶ D)
    {q r : SimplexCategoryᵒᵖ} (f : q ⟶ r) (x y : O) (a : (hom C x y).obj q) :
    (homMap F x y).app r ((hom C x y).map f a) =
      (hom D x y).map f ((homMap F x y).app q a) :=
  congr($((homMap F x y).naturality f) a)

end CategoryTheory.SimplicialEnrichment.FixedObjects
