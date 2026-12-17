/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Whole functor fields transported along a supplied equality

These lemmas compare the object and dependent map functions of two supplied
functors. The caller supplies their equality; all fields are the original fields.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 512
noncomputable section
universe uC vC uD vD uY vY

namespace CategoryTheory.Functor.FunctorEqualityTransport
open Opposite
variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]

/-- The whole object function agrees with the same supplied original function. -/
theorem objects_eq {F G : C ⥤ D} (e : G = F) : (fun A : C => G.obj A) = F.obj := by
  cases e
  rfl

/-- Every supplied arrow occurs in the same whole dependent map function. -/
theorem maps_heq {F G : C ⥤ D} (e : G = F) :
    HEq (fun (A B : C) (f : A ⟶ B) => G.map f)
      (fun (A B : C) (f : A ⟶ B) => F.map f) := by
  cases e
  rfl

/-- The entire original contravariant object function is preserved. -/
theorem source_objects_eq {F G : Cᵒᵖ ⥤ D} (e : G = F) :
    (fun A : C => G.obj (op A)) = (fun A : C => F.obj (op A)) := by
  cases e
  rfl

/-- All original contravariant arrows are preserved in one whole dependent function. -/
theorem source_maps_heq {F G : Cᵒᵖ ⥤ D} (e : G = F) :
    HEq (fun (A B : C) (j : A ⟶ B) => G.map j.op)
      (fun (A B : C) (j : A ⟶ B) => F.map j.op) := by
  cases e
  rfl

variable {Y : Type uY} [Category.{vY} Y]

/-- Both arguments of the whole original bifunctor object function are preserved. -/
theorem bifunctor_objects_eq {F G : Cᵒᵖ ⥤ Y ⥤ D} (e : G = F) :
    (fun (A : C) (T : Y) => (G.obj (op A)).obj T) =
      (fun (A : C) (T : Y) => (F.obj (op A)).obj T) := by
  cases e
  rfl

/-- The entire original bifunctor source-map family is retained. -/
theorem bifunctor_sources_heq {F G : Cᵒᵖ ⥤ Y ⥤ D} (e : G = F) :
    HEq (fun (A B : C) (j : A ⟶ B) (T : Y) => (G.map j.op).app T)
      (fun (A B : C) (j : A ⟶ B) (T : Y) => (F.map j.op).app T) := by
  cases e
  rfl

/-- The entire original bifunctor target-map family is retained. -/
theorem bifunctor_targets_heq {F G : Cᵒᵖ ⥤ Y ⥤ D} (e : G = F) :
    HEq (fun (A : C) (T U : Y) (p : T ⟶ U) => (G.obj (op A)).map p)
      (fun (A : C) (T U : Y) (p : T ⟶ U) => (F.obj (op A)).map p) := by
  cases e
  rfl

end CategoryTheory.Functor.FunctorEqualityTransport
