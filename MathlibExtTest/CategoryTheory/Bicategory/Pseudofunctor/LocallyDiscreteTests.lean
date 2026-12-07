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

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.LocallyDiscrete

/-!
# Locally discrete pseudofunctor clients

Generic clients for products, bifunctor lifting, and the natural-transformation and natural-iso
lifts between locally discrete bicategories.
-/

namespace CategoryTheory.LocallyDiscreteTests

open Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

universe vC vD vE uC uD uE

variable (C : Type uC) [Category.{vC} C]
variable (D : Type uD) [Category.{vD} D]
variable (E : Type uE) [Category.{vE} E]

example : Bicategory.IsLocallyDiscrete (LocallyDiscrete C × LocallyDiscrete D) :=
  inferInstance

example {P Q : LocallyDiscrete C ⥤ᵖ LocallyDiscrete D}
    (h : P.toPrelaxFunctor = Q.toPrelaxFunctor) : P = Q :=
  Pseudofunctor.eq_of_toPrelaxFunctor_eq_of_isLocallyDiscrete h

/-! ## Identity, composition, and product compatibility -/

example :
    (𝟭 C).toPseudofunctor = Pseudofunctor.id (LocallyDiscrete C) :=
  Functor.toPseudofunctor_id C

example (F : C ⥤ D) (G : D ⥤ E) :
    (F ⋙ G).toPseudofunctor = F.toPseudofunctor.comp G.toPseudofunctor :=
  Functor.toPseudofunctor_comp F G

example (X : LocallyDiscrete C × LocallyDiscrete D) :
    (Functor.locallyDiscreteProd C D).obj X = .mk (X.1.as, X.2.as) :=
  Functor.locallyDiscreteProd_obj C D X

example {X Y : LocallyDiscrete C × LocallyDiscrete D} (f : X ⟶ Y) :
    ((Functor.locallyDiscreteProd C D).map f).as = (f.1.as, f.2.as) :=
  Functor.locallyDiscreteProd_map C D f

section BinaryFunctor

variable (F : C × D ⥤ E)

example :
    F.toLocallyDiscretePseudofunctor₂ =
      (Functor.locallyDiscreteProd C D).comp F.toPseudofunctor :=
  Functor.toLocallyDiscretePseudofunctor₂_eq_prod_comp F

example (X : LocallyDiscrete C × LocallyDiscrete D) :
    F.toLocallyDiscretePseudofunctor₂.obj X = .mk (F.obj (X.1.as, X.2.as)) :=
  Functor.toLocallyDiscretePseudofunctor₂_obj F X

example {X Y : LocallyDiscrete C × LocallyDiscrete D} (f : X ⟶ Y) :
    F.toLocallyDiscretePseudofunctor₂.map f =
      (F.map (f.1.as ×ₘ f.2.as)).toLoc :=
  Functor.toLocallyDiscretePseudofunctor₂_map F f

end BinaryFunctor

section UnaryTransformations

variable {F G : C ⥤ D}

example (α : F ⟶ G) (X : LocallyDiscrete C) :
    (α.toLocallyDiscreteStrongTrans.app X).as = α.app X.as :=
  NatTrans.toLocallyDiscreteStrongTrans_app α X

example (e : F ≅ G) :
    (NatIso.toLocallyDiscreteEquivalence e).hom = e.hom.toLocallyDiscreteStrongTrans :=
  NatIso.toLocallyDiscreteEquivalence_hom e

example (e : F ≅ G) :
    (NatIso.toLocallyDiscreteEquivalence e).inv = e.inv.toLocallyDiscreteStrongTrans :=
  NatIso.toLocallyDiscreteEquivalence_inv e

end UnaryTransformations

section BinaryTransformations

variable {F G : C × D ⥤ E}

example (α : F ⟶ G) (X : LocallyDiscrete C × LocallyDiscrete D) :
    (α.toLocallyDiscreteStrongTrans₂.app X).as = α.app (X.1.as, X.2.as) :=
  NatTrans.toLocallyDiscreteStrongTrans₂_app α X

example (e : F ≅ G) :
    (NatIso.toLocallyDiscreteEquivalence₂ e).hom = e.hom.toLocallyDiscreteStrongTrans₂ :=
  NatIso.toLocallyDiscreteEquivalence₂_hom e

example (e : F ≅ G) :
    (NatIso.toLocallyDiscreteEquivalence₂ e).inv = e.inv.toLocallyDiscreteStrongTrans₂ :=
  NatIso.toLocallyDiscreteEquivalence₂_inv e

end BinaryTransformations

section TernaryLifts

variable {H : Type*} [Category H]
variable {F G : C × D × E ⥤ H}

example (X : LocallyDiscrete C × LocallyDiscrete D × LocallyDiscrete E) :
    F.toLocallyDiscretePseudofunctor₃.obj X =
      .mk (F.obj (X.1.as, X.2.1.as, X.2.2.as)) :=
  Functor.toLocallyDiscretePseudofunctor₃_obj F X

example (e : F ≅ G) :
    (NatIso.toLocallyDiscreteEquivalence₃ e).hom =
      Pseudofunctor.pfWhiskerLeft (Functor.locallyDiscreteProd₃ C D E)
        e.hom.toLocallyDiscreteStrongTrans :=
  NatIso.toLocallyDiscreteEquivalence₃_hom e

example (e : F ≅ G) :
    (NatIso.toLocallyDiscreteEquivalence₃ e).inv =
      Pseudofunctor.pfWhiskerLeft (Functor.locallyDiscreteProd₃ C D E)
        e.inv.toLocallyDiscreteStrongTrans :=
  NatIso.toLocallyDiscreteEquivalence₃_inv e

end TernaryLifts

end CategoryTheory.LocallyDiscreteTests
