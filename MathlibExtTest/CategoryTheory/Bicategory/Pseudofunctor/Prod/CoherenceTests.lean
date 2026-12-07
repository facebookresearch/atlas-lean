/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Coherence
/-!
# Product pseudofunctor coherence regression tests

Pins exact types and orientations of the eleven neutral combinators.
-/
namespace CategoryTheory.Pseudofunctor.CoherenceTests

open Bicategory

universe wG vG uG wU vU uU

section General

variable {A : Type uG} [Bicategory.{wG, vG} A] {A' : Type uG} [Bicategory.{wG, vG} A']
  {A'' : Type uG} [Bicategory.{wG, vG} A''] {D : Type uG} [Bicategory.{wG, vG} D]
  {D' : Type uG} [Bicategory.{wG, vG} D'] {E : Type uG} [Bicategory.{wG, vG} E]

variable (F : A ⥤ᵖ A') (F' : A' ⥤ᵖ A'') (G : D ⥤ᵖ D') (G' : D' ⥤ᵖ E)

-- prodMap_comp
example : (prodMap F G).comp (prodMap F' G') = prodMap (F.comp F') (G.comp G') :=
  prodMap_comp F F' G G'

-- prodMap_id_comp
example (D0 : Type uG) [Bicategory.{wG, vG} D0] :
    prodMap (F.comp F') (Pseudofunctor.id D0)
      = (prodMap F (Pseudofunctor.id D0)).comp (prodMap F' (Pseudofunctor.id D0)) :=
  prodMap_id_comp F F' D0

-- prodMap_comp_id
example (D0 : Type uG) [Bicategory.{wG, vG} D0] :
    prodMap (Pseudofunctor.id D0) (F.comp F')
      = (prodMap (Pseudofunctor.id D0) F).comp (prodMap (Pseudofunctor.id D0) F') :=
  prodMap_comp_id D0 F F'

-- prodMap_comp_swap
example : (prodMap F G).comp (Bicategory.Prod.swap A' D').toPseudofunctor
    = (Bicategory.Prod.swap A D).toPseudofunctor.comp (prodMap G F) :=
  prodMap_comp_swap F G

-- prodMap_comp_swap_assoc
example (L : (D' × A') ⥤ᵖ E) :
    (prodMap F G).comp ((Bicategory.Prod.swap A' D').toPseudofunctor.comp L)
    = (Bicategory.Prod.swap A D).toPseudofunctor.comp ((prodMap G F).comp L) :=
  prodMap_comp_swap_assoc F G L

-- sectR_comp_swap
example (x : A) :
    (Bicategory.Prod.sectR x D).toPseudofunctor.comp (Bicategory.Prod.swap A D).toPseudofunctor
      = (Bicategory.Prod.sectL D x).toPseudofunctor :=
  sectR_comp_swap x

-- sectL_comp_swap
example (y : D) :
    (Bicategory.Prod.sectL A y).toPseudofunctor.comp (Bicategory.Prod.swap A D).toPseudofunctor
      = (Bicategory.Prod.sectR y A).toPseudofunctor :=
  sectL_comp_swap y

end General

section Uniform

variable {P : Type uU} [Bicategory.{wU, vU} P] {Q : Type uU} [Bicategory.{wU, vU} Q]
  {R : Type uU} [Bicategory.{wU, vU} R] {T : Type uU} [Bicategory.{wU, vU} T]

-- unassoc_swap
example : (unassoc P Q R).comp
    ((prodMap (Bicategory.Prod.swap P Q).toPseudofunctor (Pseudofunctor.id R)).comp
      (Bicategory.Prod.swap (Q × P) R).toPseudofunctor)
    = (Bicategory.Prod.rev₃ P Q R).toPseudofunctor :=
  unassoc_swap

-- unassoc_swap_assoc
example (L : (R × Q × P) ⥤ᵖ T) :
    (unassoc P Q R).comp
      ((prodMap (Bicategory.Prod.swap P Q).toPseudofunctor (Pseudofunctor.id R)).comp
        ((Bicategory.Prod.swap (Q × P) R).toPseudofunctor.comp L))
    = (Bicategory.Prod.rev₃ P Q R).toPseudofunctor.comp L :=
  unassoc_swap_assoc L

-- prodMap_swap_swap
example : (prodMap (Pseudofunctor.id P) (Bicategory.Prod.swap Q R).toPseudofunctor).comp
    (Bicategory.Prod.swap P (R × Q)).toPseudofunctor
    = (Bicategory.Prod.rev₃ P Q R).toPseudofunctor.comp (unassoc R Q P) :=
  prodMap_swap_swap

-- prodMap_swap_swap_assoc
example (L : ((R × Q) × P) ⥤ᵖ T) :
    (prodMap (Pseudofunctor.id P) (Bicategory.Prod.swap Q R).toPseudofunctor).comp
      ((Bicategory.Prod.swap P (R × Q)).toPseudofunctor.comp L)
    = (Bicategory.Prod.rev₃ P Q R).toPseudofunctor.comp ((unassoc R Q P).comp L) :=
  prodMap_swap_swap_assoc L

end Uniform

#print axioms prodMap_comp
#print axioms prodMap_id_comp
#print axioms prodMap_comp_id
#print axioms prodMap_comp_swap
#print axioms prodMap_comp_swap_assoc
#print axioms sectR_comp_swap
#print axioms sectL_comp_swap
#print axioms unassoc_swap
#print axioms unassoc_swap_assoc
#print axioms prodMap_swap_swap
#print axioms prodMap_swap_swap_assoc

end CategoryTheory.Pseudofunctor.CoherenceTests
