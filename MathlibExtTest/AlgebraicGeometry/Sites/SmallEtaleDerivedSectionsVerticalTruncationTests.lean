/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDerivedSectionsVerticalTruncation

noncomputable section

universe u w

open CategoryTheory
open AlgebraicGeometry.Scheme.DerivedSections

namespace SmallEtaleDerivedSectionsVerticalTruncationTests

variable (X : AlgebraicGeometry.Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab

local instance sheafDerivedCategory : HasDerivedCategory.{(max u w) + 1} Sh :=
  HasDerivedCategory.standard Sh

local instance groupDerivedCategory : HasDerivedCategory.{(max u w) + 1} Ab :=
  HasDerivedCategory.standard Ab

example {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) :
    Γ.rightDerivedFunctorPlus.map f ≫
        (smallEtaleDerivedSectionsVerticalTruncation.{u, w} X 2).app L =
      (smallEtaleDerivedSectionsVerticalTruncation.{u, w} X 2).app K ≫
        Γ.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := Sh)).truncGE 2).map f) :=
  smallEtaleDerivedSectionsVerticalTruncation_naturality.{u, w} X 2 f

example (K : DerivedCategory.Plus Sh) :
    ((smallEtaleDerivedSectionsVerticalTruncationHomology.{u, w} X 3 3).app K) =
      (DerivedCategory.Plus.homologyFunctor Ab 3).map
        ((smallEtaleDerivedSectionsVerticalTruncation.{u, w} X 3).app K) := rfl

example (Q : Sh) :
    (Γ.rightDerivedFunctorPlusSingleHomology 2).obj Q ≅
      (Γ.rightDerivedFunctorPlusSingleHomology 0).obj Q :=
  (smallEtaleSingleDerivedHomologyIsoZero.{u, w} X 2).app Q

example (Q : Sh) :
    (Γ.rightDerivedFunctorPlusSingleHomology 3).obj Q ≅
      (Γ.rightDerivedFunctorPlusSingleHomology 0).obj Q :=
  (smallEtaleSingleDerivedHomologyIsoZero.{u, w} X 3).app Q

example (K : DerivedCategory.Plus Sh) :
    smallEtaleDerivedSectionsVerticalEdgeToSingle.{u, w} X 2 K ≫
        (smallEtaleSingleToTruncGEHomologyIso.{u, w} X 2 K).hom =
      (DerivedCategory.Plus.homologyFunctor Ab 2).map
        ((smallEtaleDerivedSectionsVerticalTruncation.{u, w} X 2).app K) :=
  smallEtaleDerivedSectionsVerticalEdgeToSingle_comp.{u, w} X 2 K

example {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor Ab 3).map (Γ.rightDerivedFunctorPlus.map f) ≫
        smallEtaleDerivedSectionsVerticalEdgeToSingle.{u, w} X 3 L =
      smallEtaleDerivedSectionsVerticalEdgeToSingle.{u, w} X 3 K ≫
        (Γ.rightDerivedFunctorPlusSingleHomology 3).map
          ((DerivedCategory.Plus.homologyFunctor Sh 3).map f) :=
  smallEtaleDerivedSectionsVerticalEdgeToSingle_naturality.{u, w} X 3 f

example (Q : Sh) : (Γ.rightDerivedFunctorPlusSingleHomology 2).obj Q ≅ Γ.obj Q :=
  (smallEtaleSingleDerivedHomologyIso.{u, w} X 2).app Q

example (Q : Sh) : (Γ.rightDerivedFunctorPlusSingleHomology 3).obj Q ≅ Γ.obj Q :=
  (smallEtaleSingleDerivedHomologyIso.{u, w} X 3).app Q

example (K : DerivedCategory.Plus Sh) :
    smallEtaleDerivedSectionsVerticalEdge.{u, w} X 2 K =
      (DerivedCategory.Plus.homologyFunctor Ab 2).map
          ((smallEtaleDerivedSectionsVerticalTruncation.{u, w} X 2).app K) ≫
        (smallEtaleSingleToTruncGEHomologyIso.{u, w} X 2 K).inv ≫
          (smallEtaleSingleDerivedHomologyIso.{u, w} X 2).hom.app
            ((DerivedCategory.Plus.homologyFunctor Sh 2).obj K) :=
  smallEtaleDerivedSectionsVerticalEdge_eq.{u, w} X 2 K

example {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor Ab 3).map (Γ.rightDerivedFunctorPlus.map f) ≫
        smallEtaleDerivedSectionsVerticalEdge.{u, w} X 3 L =
      smallEtaleDerivedSectionsVerticalEdge.{u, w} X 3 K ≫
        Γ.map ((DerivedCategory.Plus.homologyFunctor Sh 3).map f) :=
  smallEtaleDerivedSectionsVerticalEdge_naturality.{u, w} X 3 f

end SmallEtaleDerivedSectionsVerticalTruncationTests
