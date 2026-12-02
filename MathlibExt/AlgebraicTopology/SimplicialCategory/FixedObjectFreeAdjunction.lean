/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectFreeQuiver
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Free simplicial categories and their Hom families

For `O : Type u`, the free simplicial-category functor on `O × O`-indexed simplicial sets is left
adjoint to the functor taking the Hom family of a simplicial category labelled by `O`. The unit
includes generators as length-one paths; the counit evaluates paths using identities and
composition. The two triangle identities hold as fixed-label enriched functor equations.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.FixedObjectFree

variable {O : Type u}

/--
For `O : Type u`, the category of `O × O`-indexed families of simplicial sets.
-/
abbrev Families (O : Type u) := O × O → SSet.{u}

/--
For a Hom family `Q`, the simplicial quiver on `O` with `Q (x, y)` as its Hom object.
-/
def quiver (Q : Families O) : SimplicialQuiver.Data O := ⟨fun x y => Q (x, y)⟩

/--
The functor taking a Hom family on `O` to its free simplicial category of finite paths, and
extending componentwise maps to paths.
-/
def freeFunctor : Families O ⥤ FixedObjects O where
  obj Q := FreeQuiver.object (quiver Q)
  map {Q R} f := FreeQuiver.map (Q := quiver Q) (R := quiver R) (fun x y => f (x, y))
  map_id Q := by
    apply FreeQuiver.generators_ext
    intro x y
    erw [FreeQuiver.generator_map]
  map_comp f g := by
    apply FreeQuiver.generators_ext
    intro x y
    erw [FreeQuiver.generator_map]

/--
The functor taking a labelled simplicial category to its Hom family and an enriched functor to its
componentwise Hom maps.
-/
def underlyingFunctor : FixedObjects O ⥤ Families O where
  obj C p := hom C p.1 p.2
  map f p := homMap f p.1 p.2
  map_id C := by
    funext p
    exact homMap_id C p.1 p.2
  map_comp f g := by
    funext p
    exact homMap_comp f g p.1 p.2

/--
The natural transformation from a Hom family to the Hom family of its free category, including each
generator as a length-one path.
-/
def unit : 𝟭 (Families O) ⟶ freeFunctor.{u} (O := O) ⋙ underlyingFunctor.{u} (O := O) where
  app Q p := FreeQuiver.generator (quiver Q) p.1 p.2
  naturality Q R f := by
    funext p
    exact (FreeQuiver.generator_map (Q := quiver Q) (R := quiver R) (fun x y => f (x,
      y)) p.1 p.2).symm

/--
For `C : FixedObjects O`, the enriched functor from the free category on its Hom family to `C` that
evaluates finite paths by identities and composition.
-/
def evaluate (C : FixedObjects O) :
    (freeFunctor.{u} (O := O)).obj ((underlyingFunctor.{u} (O := O)).obj C) ⟶ C :=
  FreeQuiver.extend (quiver ((underlyingFunctor.{u} (O := O)).obj C)) C (fun x y => 𝟙 (hom C x y))

/--
For `C : FixedObjects O` and labels `x y : O`, the generating inclusion followed by the Hom map of
path evaluation is the identity on `hom C x y`.
-/
theorem generator_evaluate (C : FixedObjects O) (x y : O) :
    FreeQuiver.generator (quiver ((underlyingFunctor.{u} (O := O)).obj C)) x y ≫
      homMap (evaluate C) x y = 𝟙 (hom C x y) :=
  FreeQuiver.generator_extend _ _ _ x y

/--
For a fixed-label enriched functor `f : C ⟶ D`, mapping free paths by the Hom maps of `f` and then
evaluating in `D` equals evaluating in `C` and then applying `f`.
-/
theorem evaluate_naturality {C D : FixedObjects O} (f : C ⟶ D) :
    FreeQuiver.map
      (Q := quiver ((underlyingFunctor.{u} (O := O)).obj C))
      (R := quiver ((underlyingFunctor.{u} (O := O)).obj D))
      (fun x y => homMap f x y) ≫ evaluate D = evaluate C ≫ f := by
  apply FreeQuiver.generators_ext
  intro x y
  erw [homMap_comp, homMap_comp]
  calc
    _ = (homMap f x y ≫
        FreeQuiver.generator (quiver ((underlyingFunctor.{u} (O := O)).obj D)) x y) ≫
          homMap (evaluate D) x y := by
      rw [← Category.assoc]
      exact congrArg (fun k => k ≫ homMap (evaluate D) x y)
        (FreeQuiver.generator_map
          (Q := quiver ((underlyingFunctor.{u} (O := O)).obj C))
          (R := quiver ((underlyingFunctor.{u} (O := O)).obj D))
          (fun a b => homMap f a b) x y)
    _ = homMap f x y := by erw [Category.assoc, generator_evaluate, Category.comp_id]
    _ = _ := by erw [← Category.assoc, generator_evaluate, Category.id_comp]

/--
The counit from the free category on the Hom family of a labelled simplicial category to that
category, given by path evaluation.
-/
def counit : underlyingFunctor.{u} (O := O) ⋙ freeFunctor.{u} (O := O) ⟶ 𝟭 (FixedObjects O) where
  app C := evaluate C
  naturality _C _D f := evaluate_naturality f

/--
For `C : FixedObjects O` and labels `x y : O`, the generating inclusion followed by the counit Hom
map is the identity on `hom C x y`.
-/
theorem generator_counit (C : FixedObjects O) (x y : O) :
    FreeQuiver.generator (quiver ((underlyingFunctor.{u} (O := O)).obj C)) x y ≫
      homMap ((counit.{u} (O := O)).app C) x y = 𝟙 (hom C x y) :=
  generator_evaluate C x y

/--
For a Hom family `Q`, applying the free functor to its unit and then the counit at its free category
gives the identity enriched functor.
-/
theorem free_triangle (Q : Families O) :
    (freeFunctor.{u} (O := O)).map ((unit.{u} (O := O)).app Q) ≫
      (counit.{u} (O := O)).app ((freeFunctor.{u} (O := O)).obj Q) =
        𝟙 ((freeFunctor.{u} (O := O)).obj Q) := by
  apply FreeQuiver.generators_ext
  intro x y
  ext n a
  rfl

/--
For a labelled simplicial category `C`, the unit at its Hom family followed by the Hom-family image
of the counit is the identity family map.
-/
theorem underlying_triangle (C : FixedObjects O) :
    (unit.{u} (O := O)).app ((underlyingFunctor.{u} (O := O)).obj C) ≫
      (underlyingFunctor.{u} (O := O)).map ((counit.{u} (O := O)).app C) =
        𝟙 ((underlyingFunctor.{u} (O := O)).obj C) := by
  funext p
  exact generator_counit C p.1 p.2

/--
For `O : Type u`, the adjunction between the free simplicial category on a Hom family and the
Hom-family functor on `FixedObjects O`.
-/
def adjunction : freeFunctor.{u} (O := O) ⊣ underlyingFunctor.{u} (O := O) where
  unit := unit.{u} (O := O)
  counit := counit.{u} (O := O)
  left_triangle_components := free_triangle
  right_triangle_components := underlying_triangle

/--
For a Hom family `Q` and pair `p : O × O`, the adjunction unit component is the length-one
generating inclusion at `p`.
-/
theorem adjunction_unit (Q : Families O) (p : O × O) :
    (adjunction.{u} (O := O)).unit.app Q p = FreeQuiver.generator (quiver Q) p.1 p.2 := rfl

/--
For `C : FixedObjects O`, the adjunction counit is the enriched path-evaluation functor `evaluate
C`.
-/
theorem adjunction_counit (C : FixedObjects O) :
    (adjunction.{u} (O := O)).counit.app C = counit.app C := rfl

end CategoryTheory.SimplicialEnrichment.FixedObjects.FixedObjectFree
