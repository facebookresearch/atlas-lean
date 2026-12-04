/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua, OpenAI Codex

module

import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDerivedSectionsHorizontalTruncation

noncomputable section

universe u w v

open CategoryTheory
open AlgebraicGeometry.Scheme.DerivedSections

namespace SmallEtaleDerivedSectionsHorizontalTruncationTests

variable (X : AlgebraicGeometry.Scheme.{u})

local instance sheafDerivedCategory : HasDerivedCategory.{(max u w) + 1} (Sheaf X.smallEtaleTopology
  (AddCommGrpCat.{max u w})) :=
  HasDerivedCategory.standard (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))
local instance groupDerivedCategory : HasDerivedCategory.{v + 1} (AddCommGrpCat.{v}) :=
  HasDerivedCategory.standard (AddCommGrpCat.{v})

example {K L : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))} [K.IsGE
  0] [L.IsGE 0] (f : K ⟶ L) :
    ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerived 2).map
      ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))
      0).map f) ≫
        smallEtaleDerivedSectionsHorizontalEdge.{u, w} X 2 L =
      smallEtaleDerivedSectionsHorizontalEdge.{u, w} X 2 K ≫
        (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 2).map ((Sheaf.Γ
          X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.map f) :=
  smallEtaleDerivedSectionsHorizontalEdge_naturality.{u, w} X 2 f

example (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) [K.IsGE 0]
  :
    smallEtaleDerivedSectionsHorizontalEdge.{u, w} X 3 K =
      ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlusSingleIso
        3).inv.app
          ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u
            w})) 0).obj K) ≫
        (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 3).map
          ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.map
            (DerivedCategory.Plus.singleH0Inclusion K)) := rfl

example (Q : (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))) :
    ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerived 2).obj
        ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u
          w})) 0).obj
          ((DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u
            w})) 0).obj Q)) ⟶
      (DerivedCategory.Plus.homologyFunctor (AddCommGrpCat.{max u w}) 2).obj
        ((Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u
          w})) 0).obj Q)) :=
  smallEtaleDerivedSectionsHorizontalEdge.{u, w} X 2
    ((DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w}))
      0).obj Q)

end SmallEtaleDerivedSectionsHorizontalTruncationTests
