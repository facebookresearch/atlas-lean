/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.CategoryTheory.Bicategory.Strictification.Comparison.QuasiInverse

/-!
# Public clients for the specified strictification comparisons

The clients retain independent universe levels and the exact unit/counit
transformation choices, loop modifications, and internal triangles.
No global triangle modification, biadjunction, or functorial strictification
is assumed.
-/

namespace MathlibExtTest.Bicategory.Strictification.Comparison

open CategoryTheory Quiver
open CategoryTheory.Bicategory
open CategoryTheory.Bicategory.StrictificationHom
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

variable {B : Type u} [instB : Bicategory.{w, v} B]

local instance instS : Bicategory.{w, max u v} (Paths B) :=
  @stringBicategory B instB

section Unit

variable {a b c : B}

example :
    Pseudofunctor.StrongTrans (Pseudofunctor.id (Paths B))
      ((@evaluationPseudofunctor B instB).comp (@singletonPseudofunctor B instB)) :=
  @unitStrongTrans B instB

example :
    Pseudofunctor.StrongTrans
      ((@evaluationPseudofunctor B instB).comp (@singletonPseudofunctor B instB))
      (Pseudofunctor.id (Paths B)) :=
  @inverseUnitStrongTrans B instB

example (a : B) :
    (@unitStrongTrans B instB).app (a : Paths B) =
      (Path.nil : HomCategory a a) :=
  unitStrongTrans_app a

example (a : B) :
    (@inverseUnitStrongTrans B instB).app (a : Paths B) =
      (Path.nil : HomCategory a a) :=
  inverseUnitStrongTrans_app a

example (p : HomCategory a b) :
    (@unitStrongTrans B instB).naturality p =
      (concatRightUnitorNatIso a b).app p ≪≫ (unitIso a b).app p ≪≫
        ((concatLeftUnitorNatIso a b).app
          ((singletonFunctor a b).obj (pathEval p))).symm :=
  unitStrongTrans_naturality a b p

example (p : HomCategory a b) :
    (@inverseUnitStrongTrans B instB).naturality p =
      (concatRightUnitorNatIso a b).app ((singletonFunctor a b).obj (pathEval p)) ≪≫
        ((unitIso a b).app p).symm ≪≫ ((concatLeftUnitorNatIso a b).app p).symm :=
  inverseUnitStrongTrans_naturality a b p

example (a : B) :
    (unitIso a a).app (Path.nil : HomCategory a a) = emptyIdentityIso a :=
  unitIso_nil a

example (a : B) :
    ((unitIso a a).app (Path.nil : HomCategory a a)).hom ≫
        (singletonFunctor a a).map (structuralPathMapId a).hom ≫
        (emptyIdentityIso a).inv =
      @CategoryStruct.id (@HomCategory B instB a a)
        (inferInstance : Category.{w}
          (InducedCategory
            (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
            (@pathEval B instB a a))).toCategoryStruct
        (Path.nil : @HomCategory B instB a a) :=
  comparison_unit_identity a

example :
    Bicategory.Equivalence (Pseudofunctor.id (Paths B))
      ((@evaluationPseudofunctor B instB).comp (@singletonPseudofunctor B instB)) :=
  @unitAdjointEquivalence B instB

example : (@unitAdjointEquivalence B instB).hom = @unitStrongTrans B instB :=
  unitAdjointEquivalence_hom

example : (@unitAdjointEquivalence B instB).inv = @inverseUnitStrongTrans B instB :=
  unitAdjointEquivalence_inv

example : (@unitAdjointEquivalence B instB).unit = @unitLoopIso B instB :=
  unitAdjointEquivalence_unit

example : (@unitAdjointEquivalence B instB).counit = @counitLoopIso B instB :=
  unitAdjointEquivalence_counit

example (a : B) :
    (@unitAdjointEquivalence B instB).hom.app (a : Paths B) =
      (Path.nil : HomCategory a a) :=
  unitAdjointEquivalence_hom_app a

example (a : B) :
    (@unitAdjointEquivalence B instB).inv.app (a : Paths B) =
      (Path.nil : HomCategory a a) :=
  unitAdjointEquivalence_inv_app a

example :
    let e := @unitAdjointEquivalence B instB
    Bicategory.leftZigzagIso e.unit e.counit =
      Pseudofunctor.StrongTrans.leftUnitor e.hom ≪≫
        (Pseudofunctor.StrongTrans.rightUnitor e.hom).symm :=
  (@unitAdjointEquivalence B instB).left_triangle

example :
    let e := @unitAdjointEquivalence B instB
    Bicategory.rightZigzagIso e.unit e.counit =
      Pseudofunctor.StrongTrans.rightUnitor e.inv ≪≫
        (Pseudofunctor.StrongTrans.leftUnitor e.inv).symm :=
  Bicategory.Equivalence.right_triangle (@unitAdjointEquivalence B instB)

end Unit

section Counit

variable {a b c : B}

example :
    Pseudofunctor.StrongTrans
      ((@singletonPseudofunctor B instB).comp (@evaluationPseudofunctor B instB))
      (Pseudofunctor.id B) :=
  @counitStrongTrans B instB

example :
    Pseudofunctor.StrongTrans (Pseudofunctor.id B)
      ((@singletonPseudofunctor B instB).comp (@evaluationPseudofunctor B instB)) :=
  @reverseCounitStrongTrans B instB

example (a : B) : (@counitStrongTrans B instB).app a = 𝟙 a :=
  counitStrongTrans_app a

example (a : B) : (@reverseCounitStrongTrans B instB).app a = 𝟙 a :=
  reverseCounitStrongTrans_app a

example (f : a ⟶ b) :
    (@counitStrongTrans B instB).naturality f =
      ρ_ (𝟙 a ≫ f) ≪≫ (counitIso a b).app f ≪≫ (λ_ f).symm :=
  counitStrongTrans_naturality f

example (f : a ⟶ b) :
    (@reverseCounitStrongTrans B instB).naturality f =
      ρ_ f ≪≫ ((counitIso a b).app f).symm ≪≫ (λ_ (𝟙 a ≫ f)).symm :=
  reverseCounitStrongTrans_naturality f

example (a : B) :
    @Pseudofunctor.mapId B instB B instB
      ((@singletonPseudofunctor B instB).comp (@evaluationPseudofunctor B instB)) a =
        λ_ (𝟙 a) :=
  singletonEvaluation_mapId a

example (f : a ⟶ b) (g : b ⟶ c) :
    @Pseudofunctor.mapComp B instB B instB
      ((@singletonPseudofunctor B instB).comp (@evaluationPseudofunctor B instB))
      a b c f g =
        (α_ (𝟙 a) f g).symm ≪≫
          Bicategory.whiskerLeftIso (𝟙 a ≫ f) (λ_ g).symm :=
  singletonEvaluation_mapComp f g

example :
    Bicategory.Equivalence
      ((@singletonPseudofunctor B instB).comp (@evaluationPseudofunctor B instB))
      (Pseudofunctor.id B) :=
  @counitAdjointEquivalence B instB

example : (@counitAdjointEquivalence B instB).hom = @counitStrongTrans B instB :=
  counitAdjointEquivalence_hom

example : (@counitAdjointEquivalence B instB).inv = @reverseCounitStrongTrans B instB :=
  counitAdjointEquivalence_inv

example : (@counitAdjointEquivalence B instB).unit = @counitAdjointUnitIso B instB :=
  counitAdjointEquivalence_unit

example : (@counitAdjointEquivalence B instB).counit = @counitAdjointCounitIso B instB :=
  counitAdjointEquivalence_counit

example :
    let e := @counitAdjointEquivalence B instB
    Bicategory.leftZigzagIso e.unit e.counit = λ_ e.hom ≪≫ (ρ_ e.hom).symm :=
  counitAdjointEquivalence_left_triangle

example :
    let e := @counitAdjointEquivalence B instB
    Bicategory.rightZigzagIso e.unit e.counit = ρ_ e.inv ≪≫ (λ_ e.inv).symm :=
  counitAdjointEquivalence_right_triangle

end Counit

example : (@evaluationQuasiInverse B instB).inverse = @singletonPseudofunctor B instB :=
  evaluationQuasiInverse_inverse

example :
    (@evaluationQuasiInverse B instB).unitEquiv =
      (@unitAdjointEquivalence B instB).symm :=
  evaluationQuasiInverse_unitEquiv

example :
    (@evaluationQuasiInverse B instB).counitEquiv = @counitAdjointEquivalence B instB :=
  evaluationQuasiInverse_counitEquiv

end MathlibExtTest.Bicategory.Strictification.Comparison
