/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import Mathlib.CategoryTheory.Opposites

/-!
# Mapping laws through whole original object and map functions

The object function and every given map are related to the actual functor
fields by whole equality or HEq. The original functor laws then give the
complete source and target equations before any native value is substituted.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 512
noncomputable section
universe uC vC uD vD

namespace CategoryTheory.Functor.WholeMappingTransport
open Opposite

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]

set_option maxHeartbeats 200000 in
-- Preserve the same whole original object/map functions at the identity.
theorem source_id (F : Cᵒᵖ ⥤ D) (E : C → D)
    (e : E = fun A => F.obj (op A))
    (m : ∀ A B : C, (A ⟶ B) → (E B ⟶ E A))
    (hm : HEq m (fun (A B : C) (j : A ⟶ B) => F.map j.op)) (A : C) :
    m A A (𝟙 A) = 𝟙 (E A) := by
  cases e
  have hm' : m = (fun (A B : C) (j : A ⟶ B) => F.map j.op) := eq_of_heq hm
  cases hm'
  simpa only [op_id] using F.map_id (op A)

set_option maxHeartbeats 200000 in
-- Preserve all three original arrows in the full contravariant equation.
theorem source_comp (F : Cᵒᵖ ⥤ D) (E : C → D)
    (e : E = fun A => F.obj (op A))
    (m : ∀ A B : C, (A ⟶ B) → (E B ⟶ E A))
    (hm : HEq m (fun (A B : C) (j : A ⟶ B) => F.map j.op))
    {A M B : C} (k : A ⟶ M) (r : M ⟶ B) :
    m A B (k ≫ r) = m M B r ≫ m A M k := by
  cases e
  have hm' : m = (fun (A B : C) (j : A ⟶ B) => F.map j.op) := eq_of_heq hm
  cases hm'
  change F.map (k ≫ r).op = F.map r.op ≫ F.map k.op
  rw [op_comp, F.map_comp]

set_option maxHeartbeats 200000 in
-- Retain the original provided factorization arrow and its exact equality.
theorem source_fac (F : Cᵒᵖ ⥤ D) (E : C → D)
    (e : E = fun A => F.obj (op A))
    (m : ∀ A B : C, (A ⟶ B) → (E B ⟶ E A))
    (hm : HEq m (fun (A B : C) (j : A ⟶ B) => F.map j.op))
    {A M B : C} (k : A ⟶ M) (r : M ⟶ B) (f : A ⟶ B) (h : k ≫ r = f) :
    m A B f = m M B r ≫ m A M k := by
  exact (congrArg (m A B) h.symm).trans (source_comp F E e m hm k r)

end CategoryTheory.Functor.WholeMappingTransport
