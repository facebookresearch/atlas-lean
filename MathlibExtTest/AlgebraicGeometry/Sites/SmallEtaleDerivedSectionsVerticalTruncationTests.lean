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


local instance sheafDerivedCategory : HasDerivedCategory.{(max u w) + 1} (Sheaf
    X.smallEtaleTopology (AddCommGrpCat.{max u w}) ) :=
  HasDerivedCategory.standard (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))

local instance groupDerivedCategory : HasDerivedCategory.{(max u w) + 1} (AddCommGrpCat.{max u w})
    :=
  HasDerivedCategory.standard (AddCommGrpCat.{max u w})

example {K L : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )} (f :
    K ⟶ L) :
    (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.map f ≫
        (smallEtaleDerivedSectionsVerticalTruncation.{u, w} X 2).app L =
      (smallEtaleDerivedSectionsVerticalTruncation.{u, w} X 2).app K ≫
        (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := (Sheaf X.smallEtaleTopology
              (AddCommGrpCat.{max u w}) ))).truncGE 2).map f) :=
  smallEtaleDerivedSectionsVerticalTruncation_naturality.{u, w} X 2 f

example (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) :
    ((smallEtaleDerivedSectionsVerticalTruncationHomology.{u, w} X 3 3).app K) =
      (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 3).map
        ((smallEtaleDerivedSectionsVerticalTruncation.{u, w} X 3).app K) := rfl

example (Q : (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) :
    ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
        ).rightDerivedFunctorPlusSingleHomology 2).obj Q ≅
      ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
          ).rightDerivedFunctorPlusSingleHomology 0).obj Q :=
  (smallEtaleSingleDerivedHomologyIsoZero.{u, w} X 2).app Q

example (Q : (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) :
    ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
        ).rightDerivedFunctorPlusSingleHomology 3).obj Q ≅
      ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
          ).rightDerivedFunctorPlusSingleHomology 0).obj Q :=
  (smallEtaleSingleDerivedHomologyIsoZero.{u, w} X 3).app Q

example (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) :
    smallEtaleDerivedSectionsVerticalEdgeToSingle.{u, w} X 2 K ≫
        (smallEtaleSingleToTruncGEHomologyIso.{u, w} X 2 K).hom =
      (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 2).map
        ((smallEtaleDerivedSectionsVerticalTruncation.{u, w} X 2).app K) :=
  smallEtaleDerivedSectionsVerticalEdgeToSingle_comp.{u, w} X 2 K

example {K L : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )} (f :
    K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 3).map ((Sheaf.Γ
        X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlus.map f) ≫
        smallEtaleDerivedSectionsVerticalEdgeToSingle.{u, w} X 3 L =
      smallEtaleDerivedSectionsVerticalEdgeToSingle.{u, w} X 3 K ≫
        ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
            ).rightDerivedFunctorPlusSingleHomology 3).map
          ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology
              (AddCommGrpCat.{max u w}) ) 3).map f) :=
  smallEtaleDerivedSectionsVerticalEdgeToSingle_naturality.{u, w} X 3 f

example (Q : (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )) : ((Sheaf.Γ
    X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlusSingleHomology 2).obj
    Q ≅ (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).obj Q :=
  (smallEtaleSingleDerivedHomologyIso.{u, w} X 2).app Q

example (Q : (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )) : ((Sheaf.Γ
    X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlusSingleHomology 3).obj
    Q ≅ (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).obj Q :=
  (smallEtaleSingleDerivedHomologyIso.{u, w} X 3).app Q

example (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) :
    smallEtaleDerivedSectionsVerticalEdge.{u, w} X 2 K =
      (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 2).map
          ((smallEtaleDerivedSectionsVerticalTruncation.{u, w} X 2).app K) ≫
        (smallEtaleSingleToTruncGEHomologyIso.{u, w} X 2 K).inv ≫
          (smallEtaleSingleDerivedHomologyIso.{u, w} X 2).hom.app
            ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology
                (AddCommGrpCat.{max u w}) ) 2).obj K) :=
  smallEtaleDerivedSectionsVerticalEdge_eq.{u, w} X 2 K

example {K L : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )} (f :
    K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 3).map ((Sheaf.Γ
        X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlus.map f) ≫
        smallEtaleDerivedSectionsVerticalEdge.{u, w} X 3 L =
      smallEtaleDerivedSectionsVerticalEdge.{u, w} X 3 K ≫
        (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).map
            ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology
            (AddCommGrpCat.{max u w}) ) 3).map f) :=
  smallEtaleDerivedSectionsVerticalEdge_naturality.{u, w} X 3 f

end SmallEtaleDerivedSectionsVerticalTruncationTests
