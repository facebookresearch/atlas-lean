/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDerivedSectionsDegreeZeroTruncation

noncomputable section

universe u w v

open CategoryTheory
open AlgebraicGeometry.Scheme.DerivedSections

namespace SmallEtaleDerivedSectionsDegreeZeroTruncationTests

variable (X : AlgebraicGeometry.Scheme.{u})

local instance sheafDerivedCategory : HasDerivedCategory.{(max u w) + 1} (Sheaf X.smallEtaleTopology
  (AddCommGrpCat.{max u w})) :=
  HasDerivedCategory.standard (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))
local instance groupDerivedCategory : HasDerivedCategory.{v + 1} (AddCommGrpCat.{v}) :=
  HasDerivedCategory.standard (AddCommGrpCat.{v})

example (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) [K.IsGE 0]
  :
    (smallEtaleDerivedSectionsDegreeZeroIso.{u, w} X K).hom =
      smallEtaleDerivedSectionsVerticalEdge.{u, w} X 0 K := rfl

example (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) [K.IsGE 0]
  :
    (smallEtaleDerivedSectionsDegreeZeroIso.{u, w} X K).inv =
      ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusSingleUnit
        0).app
          ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u
            w})) 0).obj K) ≫
        (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 0).map
          ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.map
            (DerivedCategory.Plus.singleH0Inclusion K)) :=
  smallEtaleDerivedSectionsDegreeZeroIso_inv.{u, w} X K

example {K L : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))} [K.IsGE
  0] [L.IsGE 0] (f : K ⟶ L) :
    (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).map
      ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))
      0).map f) ≫
        smallEtaleDerivedSectionsHorizontalUnitZero.{u, w} X L =
      smallEtaleDerivedSectionsHorizontalUnitZero.{u, w} X K ≫
        (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 0).map ((Sheaf.Γ
          X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.map f) :=
  smallEtaleDerivedSectionsHorizontalUnitZero_naturality.{u, w} X f

example (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) [K.IsGE 0]
  :
    smallEtaleDerivedSectionsHorizontalUnitZero.{u, w} X K ≫
        smallEtaleDerivedSectionsVerticalEdge.{u, w} X 0 K =
      𝟙 ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).obj
        ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u
        w})) 0).obj K)) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u
    w})).rightDerivedFunctorPlusHorizontalUnitZero_comp_verticalEdge K

example (Q : (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) :
    smallEtaleDerivedSectionsVerticalEdge.{u, w} X 0
        ((DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))
          0).obj Q) ≫
      smallEtaleDerivedSectionsHorizontalUnitZero.{u, w} X
        ((DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))
          0).obj Q) =
      𝟙 ((DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 0).obj
        ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u
          w})) 0).obj Q))) :=
  (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u
    w})).rightDerivedFunctorPlusVerticalEdge_comp_horizontalUnitZero
    ((DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))
      0).obj Q)

end SmallEtaleDerivedSectionsDegreeZeroTruncationTests
