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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans

/-!
# Canonical whole identity-whiskering readbacks

The whole identity pseudofunctor leaves transformation components and
naturality unchanged. The right identity readback explicitly cancels its
actual identity compositor cells. These equalities reindex only full
pseudofunctor endpoints and preserve the original transformations.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

/-- Whole right whiskering by the actual identity pseudofunctor. -/
theorem pfWhiskerRight_identity_heq {F G : Pseudofunctor A B}
    (eta : Pseudofunctor.StrongTrans F G) :
    HEq (pfWhiskerRight eta (Pseudofunctor.id B)) eta := by
  apply StrongTrans.st_hext (Pseudofunctor.comp_id' F) (Pseudofunctor.comp_id' G) HEq.rfl
  apply heq_of_eq
  funext a b f
  apply Iso.ext
  change 𝟙 _ ≫ (eta.naturality f).hom ≫ 𝟙 _ = (eta.naturality f).hom
  simp only [Category.id_comp, Category.comp_id]

/-- Whole left whiskering by the actual identity pseudofunctor. -/
theorem pfWhiskerLeft_id_heq {F G : Pseudofunctor A B}
    (eta : Pseudofunctor.StrongTrans F G) :
    HEq (pfWhiskerLeft (Pseudofunctor.id A) eta) eta :=
  StrongTrans.st_hext (Pseudofunctor.id_comp' F) (Pseudofunctor.id_comp' G) HEq.rfl HEq.rfl

/-- Right whiskering follows an equality of whole pseudofunctors, with its dependent endpoints. -/
theorem pfWhiskerRight_functor_eq_heq {F G : Pseudofunctor A B}
    (eta : Pseudofunctor.StrongTrans F G) {H0 H1 : Pseudofunctor B C} (h : H0 = H1) :
    HEq (pfWhiskerRight eta H0) (pfWhiskerRight eta H1) := by
  cases h
  rfl

/-- Left whiskering follows an equality of whole pseudofunctors, with its dependent endpoints. -/
theorem pfWhiskerLeft_functor_eq_heq {F0 F1 : Pseudofunctor A B} (h : F0 = F1)
    {G H : Pseudofunctor B C} (eta : Pseudofunctor.StrongTrans G H) :
    HEq (pfWhiskerLeft F0 eta) (pfWhiskerLeft F1 eta) := by
  cases h
  rfl

#print axioms pfWhiskerRight_identity_heq
#print axioms pfWhiskerLeft_id_heq
#print axioms pfWhiskerRight_functor_eq_heq
#print axioms pfWhiskerLeft_functor_eq_heq

end CategoryTheory.Pseudofunctor
