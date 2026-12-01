/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHomFrontFamily
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Coherent simplices associated with Hom simplices

A simplex τ : Δ[n] → Hom(x, y) in a simplicially enriched category determines a coherent
(n+1)-simplex. Each front object is x and its last object is y. Its front-to-last maps use the
maximum front vertex of a path, whose invariance under front-path union gives the
compatible-family composition law.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.HomSimplex
open SimplicialEnrichment PathLastMaximum
variable {C : Carrier.{u}} {n : ℕ} (x y : C) (τ : (Δ[n] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

/-- Map a last-interval path nerve to Hom(x, y) by taking its maximum front vertex and then applying
τ.
-/
def lastMap (i : Fin (n + 1)) : nerve (LastPath.{u} i) ⟶ (x ⟶[SSet.{u}] y) :=
  nerveMap (maximumFunctor i) ≫ (SSet.stdSimplex.isoNerve.{u} n).inv ≫ τ

/-- At each simplicial degree, lastMap applies τ to the nerve chain of front maxima. -/
theorem lastMap_apply (i : Fin (n + 1)) (q : SimplexCategoryᵒᵖ)
    (p : (nerve (LastPath.{u} i)).obj q) :
    (lastMap x y τ i).app q p = τ.app q ((SSet.stdSimplex.isoNerve.{u} n).inv.app q (p ⋙
      maximumFunctor i)) := rfl

/-- Union with a front path leaves the lastMap value equal to that of the last-interval factor. -/
theorem lastMap_compose (i j : Fin (n + 1)) (q : SimplexCategoryᵒᵖ)
    (p : (nerve (SimplicialThickening.Path (ULift.up.{u} i.castSucc) (ULift.up.{u}
      j.castSucc))).obj q)
    (r : (nerve (LastPath.{u} j)).obj q) :
    (lastMap x y τ i).app q
        (p.prod' r ⋙ SimplicialThickening.compFunctor (.mk (ULift.up i.castSucc))
          (SimplicialThickening.mk (ULift.up j.castSucc)) (SimplicialThickening.mk (ULift.up
            (Fin.last (n + 1))))) =
      (lastMap x y τ j).app q r := by
  change τ.app q ((SSet.stdSimplex.isoNerve.{u} n).inv.app q
      ((p.prod' r ⋙ SimplicialThickening.compFunctor _ _ _) ⋙ maximumFunctor i)) =
    τ.app q ((SSet.stdSimplex.isoNerve.{u} n).inv.app q (r ⋙ maximumFunctor j))
  congr 2
  refine Functor.ext (fun k => ULift.ext (maximum_compose i j (p.obj k) (r.obj k))) ?_
  intro k l f
  exact Subsingleton.elim _ _

/-- The compatible last-interval family defined by the front-maximum maps of τ. -/
def family : HomFrontFamily.Family x y n where
  map := lastMap x y τ
  map_comp := lastMap_compose x y τ

/-!
# Coherent simplices associated with Hom simplices

A simplex τ : Δ[n] → Hom(x, y) in a simplicially enriched category determines a coherent
(n+1)-simplex. Each front object is x and its last object is y. Its front-to-last maps use the
maximum front vertex of a path, whose invariance under front-path union gives the
compatible-family composition law.
-/

/-- The vertex assignment x on the front ordinal and y at its last vertex. -/
abbrev object (a : Fin (n + 2)) : C := HomFrontFamily.object x y a

/-- Every front vertex of the Hom-simplex assignment is x. -/
theorem object_front (i : Fin (n + 1)) : object x y i.castSucc = x :=
  HomFrontFamily.object_front x y i

/-- Its last vertex is y. -/
theorem object_last : object x y (Fin.last (n + 1)) = y := HomFrontFamily.object_last x y

/-- The interval Hom maps of the compatible family associated with τ. -/
def homMap (a b : Fin (n + 2)) :
    nerve (SimplicialThickening.Path (ULift.up.{u} a) (ULift.up.{u} b)) ⟶
      (object x y a ⟶[SSet.{u}] object x y b) :=
  HomFrontFamily.homMap x y (family x y τ) a b

/-- After endpoint transport, a front-to-last Hom map is the corresponding lastMap. -/
theorem homMap_last (i : Fin (n + 1)) :
    homMap x y τ i.castSucc (Fin.last (n + 1)) ≫
      eqToHom (congrArg₂ (fun a b : C => a ⟶[SSet.{u}] b) (object_front x y i)
        (object_last x y)) = lastMap
        x y τ i :=
  HomFrontFamily.homMap_last x y (family x y τ) i

/-- A front-to-front Hom map factors through the enriched identity of x. -/
theorem homMap_front (i j : Fin (n + 1)) :
    homMap x y τ i.castSucc j.castSucc ≫
      eqToHom (congrArg₂ (fun a b : C => a ⟶[SSet.{u}] b) (object_front x y i)
        (object_front x y j)) =
      CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} x :=
  HomFrontFamily.homMap_front x y (family x y τ) i j

/-- The last-to-last Hom map factors through the enriched identity of y. -/
theorem homMap_last_last :
    homMap x y τ (Fin.last (n + 1)) (Fin.last (n + 1)) ≫
      eqToHom (congrArg₂ (fun a b : C => a ⟶[SSet.{u}] b) (object_last x y) (object_last x y)) =
      CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} y :=
  HomFrontFamily.homMap_last_last x y (family x y τ)

/-- The Hom-simplex maps preserve the enriched identity at every vertex. -/
theorem homMap_id (a : Fin (n + 2)) :
    eId SSet.{u} (SimplicialThickening.mk (ULift.up.{u} a)) ≫ homMap x y τ a a =
      eId SSet.{u} (object x y a) :=
  HomFrontFamily.homMap_id x y (family x y τ) a

/-- The Hom-simplex maps preserve enriched composition. -/
theorem homMap_comp (a b c : Fin (n + 2)) :
    eComp SSet.{u} (SimplicialThickening.mk (ULift.up.{u} a))
      (SimplicialThickening.mk (ULift.up.{u} b)) (SimplicialThickening.mk (ULift.up.{u} c))
        ≫ homMap x y τ a c =
      (homMap x y τ a b ⊗ₘ homMap x y τ b c) ≫ eComp SSet.{u} (object x y a) (object
        x y b) (object x y c) :=
  HomFrontFamily.homMap_comp x y (family x y τ) a b c

/-- The coherent (n+1)-simplex associated with τ : Δ[n] → Hom(x, y). -/
def simplex : coherentSimplex.{u} ⦋n + 1⦌ ⟶ C := HomFrontFamily.simplex x y (family x y τ)

/-- The coherent simplex associated with τ sends every front vertex to x. -/
theorem simplex_front (i : Fin (n + 1)) : (simplex x y τ).obj (.mk (ULift.up i.castSucc)) = x :=
  HomFrontFamily.simplex_front x y (family x y τ) i

/-- The coherent simplex associated with τ sends its last vertex to y. -/
theorem simplex_last : (simplex x y τ).obj (.mk (ULift.up (Fin.last (n + 1)))) = y :=
  HomFrontFamily.simplex_last x y (family x y τ)

end CategoryTheory.CoherentRealization.HomSimplex
