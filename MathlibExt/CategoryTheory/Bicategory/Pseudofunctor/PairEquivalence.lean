/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.PairMap
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Equivalence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport

/-!
# Whole adjoint equivalences of paired pseudofunctors

The original pair of identity functors is the diagonal. Precomposition
of the genuine product equivalence preserves both complete component
functors, their unit and compositor fields and both adjunction triangles.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- The actual diagonal retains both whole identity pseudofunctors. -/
abbrev pairDiagonal (A : Type uA) [Bicategory.{wA, vA} A] : A ⥤ᵖ (A × A) :=
  pair (Pseudofunctor.id A) (Pseudofunctor.id A)

/-- The same diagonal followed by the product functor is exactly the whole original pair. -/
theorem pairDiagonal_prodMap (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) :
    (pairDiagonal A).comp (prodMap F G) = pair F G :=
  (pair_prodMap (Pseudofunctor.id A) (Pseudofunctor.id A) F G).trans
    (congrArg₂ pair (Pseudofunctor.id_comp' F) (Pseudofunctor.id_comp' G))

/-- Both actual paired functors have the genuine adjoint equivalence from their complete original
component equivalences. -/
def pairEquivalence {F F' : A ⥤ᵖ B} {G G' : A ⥤ᵖ C}
    (eF : Bicategory.Equivalence F F') (eG : Bicategory.Equivalence G G') :
    Bicategory.Equivalence (pair F G) (pair F' G') :=
  Bicategory.Equivalence.rebase (pairDiagonal_prodMap F G).symm (pairDiagonal_prodMap F' G').symm
    (equivPfWhiskerLeft (pairDiagonal A) (equivProdMap eF eG))

end CategoryTheory.Pseudofunctor
