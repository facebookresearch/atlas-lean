/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusVerticalTruncation
import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleAbelianSheafInstances

noncomputable section

universe u w v

open CategoryTheory
open AlgebraicGeometry.Scheme.DerivedSections

namespace SmallEtaleDerivedSectionsVerticalTruncationTests

variable (X : AlgebraicGeometry.Scheme.{u})


local instance sheafDerivedCategory : HasDerivedCategory.{(max u w) + 1} (Sheaf
    X.smallEtaleTopology (AddCommGrpCat.{max u w}) ) :=
  HasDerivedCategory.standard (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))

local instance groupDerivedCategory : HasDerivedCategory.{v + 1} (AddCommGrpCat.{v}) :=
  HasDerivedCategory.standard (AddCommGrpCat.{v})

example {K L : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )} (f :
    K ⟶ L) :
    (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.map f ≫
        ((Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalTruncation 2).app L =
      ((Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalTruncation 2).app K ≫
        (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := (Sheaf X.smallEtaleTopology
              (AddCommGrpCat.{max u w}) ))).truncGE 2).map f) :=
  (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalTruncation_naturality 2 f

example (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) :
    (((Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalTruncationHomology 3 3).app K) =
      (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 3).map
        (((Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalTruncation 3).app K) := rfl

example (Q : (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) :
    ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
        ).rightDerivedFunctorPlusSingleHomology 2).obj Q ≅
      ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
          ).rightDerivedFunctorPlusSingleHomology 0).obj Q :=
  ((Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusSingleHomologyIsoZero 2).app Q

example (Q : (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) :
    ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
        ).rightDerivedFunctorPlusSingleHomology 3).obj Q ≅
      ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
          ).rightDerivedFunctorPlusSingleHomology 0).obj Q :=
  ((Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusSingleHomologyIsoZero 3).app Q

example (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) :
    (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalEdgeToSingle 2 K ≫
        ((Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusSingleToTruncGEHomologyIso 2 K).hom =
      (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 2).map
        (((Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalTruncation 2).app K) :=
  (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalEdgeToSingle_comp 2 K

example {K L : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )} (f :
    K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 3).map ((Sheaf.Γ
        X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlus.map f) ≫
        (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalEdgeToSingle 3 L =
      (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalEdgeToSingle 3 K ≫
        ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})
            ).rightDerivedFunctorPlusSingleHomology 3).map
          ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology
              (AddCommGrpCat.{max u w}) ) 3).map f) :=
  (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalEdgeToSingle_naturality 3 f

example (Q : (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )) : ((Sheaf.Γ
    X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlusSingleHomology 2).obj
    Q ≅ (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).obj Q :=
  ((Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusSingleHomologyIsoSelf 2).app Q

example (Q : (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )) : ((Sheaf.Γ
    X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlusSingleHomology 3).obj
    Q ≅ (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).obj Q :=
  ((Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusSingleHomologyIsoSelf 3).app Q

example (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) :
    (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalEdge 2 K =
      (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 2).map
          (((Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalTruncation 2).app K) ≫
        ((Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusSingleToTruncGEHomologyIso 2 K).inv ≫
          ((Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusSingleHomologyIsoSelf 2).hom.app
            ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology
                (AddCommGrpCat.{max u w}) ) 2).obj K) :=
  (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalEdge_eq 2 K

example {K L : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}) )} (f :
    K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 3).map ((Sheaf.Γ
        X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).rightDerivedFunctorPlus.map f) ≫
        (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalEdge 3 L =
      (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalEdge 3 K ≫
        (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w}) ).map
            ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology
            (AddCommGrpCat.{max u w}) ) 3).map f) :=
  (Sheaf.Γ X.smallEtaleTopology
        (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusVerticalEdge_naturality 3 f

end SmallEtaleDerivedSectionsVerticalTruncationTests
