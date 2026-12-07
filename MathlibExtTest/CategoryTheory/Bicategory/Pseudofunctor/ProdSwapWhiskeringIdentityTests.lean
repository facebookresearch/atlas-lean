/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Swap
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Identity

/-!
# Typed interface checks for the product swap involution and identity whiskering

Swapping the two factors of a product bicategory twice is the identity
pseudofunctor, and whiskering a strong transformation by the identity
pseudofunctor on either side returns the transformation itself, heterogeneously
over the unit equalities of pseudofunctor composition.
-/

namespace CategoryTheory

open Bicategory Pseudofunctor

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]

/-- Swapping twice is the identity as a complete pseudofunctor. -/
example :
    (Bicategory.Prod.swap A B).toPseudofunctor.comp
        (Bicategory.Prod.swap B A).toPseudofunctor = Pseudofunctor.id (A × B) :=
  Gurski.AlgebraicTrihomFrames.swap_comp_swap_full

/-- Right whiskering by the identity pseudofunctor returns the transformation. -/
example {F G : Pseudofunctor A B} (eta : Pseudofunctor.StrongTrans F G) :
    HEq (pfWhiskerRight eta (Pseudofunctor.id B)) eta :=
  Pseudofunctor.pfWhiskerRight_identity_heq eta

/-- Left whiskering by the identity pseudofunctor returns the transformation. -/
example {F G : Pseudofunctor A B} (eta : Pseudofunctor.StrongTrans F G) :
    HEq (pfWhiskerLeft (Pseudofunctor.id A) eta) eta :=
  Pseudofunctor.pfWhiskerLeft_id_heq eta

end CategoryTheory
