/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module
public import MathlibExt.CategoryTheory.Functor.FunctorEqualityTransport
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 512
noncomputable section
universe uC vC uD vD uY vY
open CategoryTheory Opposite Functor.FunctorEqualityTransport
namespace CategoryTheory.Functor.FunctorEqualityTransportTests
variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
example (F G : C ⥤ D) (e : G = F) : G = F := e
example (F G : C ⥤ D) (e : G = F) : (fun A : C => G.obj A) = F.obj := objects_eq e
example (F G : C ⥤ D) (e : G = F) :
    HEq (fun (A B : C) (f : A ⟶ B) => G.map f)
      (fun (A B : C) (f : A ⟶ B) => F.map f) := maps_heq e
example (F G : Cᵒᵖ ⥤ D) (e : G = F) :
    (fun A : C => G.obj (op A)) = (fun A : C => F.obj (op A)) := source_objects_eq e
example (F G : Cᵒᵖ ⥤ D) (e : G = F) :
    HEq (fun (A B : C) (f : A ⟶ B) => G.map f.op)
      (fun (A B : C) (f : A ⟶ B) => F.map f.op) := source_maps_heq e
example (F G : C ⥤ D) (e : G = F) : G = F := by
  fail_if_success have _h : G = F := rfl
  exact e
example (F G : Cᵒᵖ ⥤ D) (e : G = F) {A M B : C} (f : A ⟶ M) (g : M ⟶ B) :
    G.map (f ≫ g).op = G.map g.op ≫ G.map f.op := by
  cases e
  exact F.map_comp g.op f.op
variable {Y : Type uY} [Category.{vY} Y]
example (F G : Cᵒᵖ ⥤ Y ⥤ D) (e : G = F) :
    (fun (A : C) (T : Y) => (G.obj (op A)).obj T) =
      (fun (A : C) (T : Y) => (F.obj (op A)).obj T) := bifunctor_objects_eq e
example (F G : Cᵒᵖ ⥤ Y ⥤ D) (e : G = F) :
    HEq (fun (A B : C) (f : A ⟶ B) (T : Y) => (G.map f.op).app T)
      (fun (A B : C) (f : A ⟶ B) (T : Y) => (F.map f.op).app T) := bifunctor_sources_heq e
example (F G : Cᵒᵖ ⥤ Y ⥤ D) (e : G = F) :
    HEq (fun (A : C) (T U : Y) (q : T ⟶ U) => (G.obj (op A)).map q)
      (fun (A : C) (T U : Y) (q : T ⟶ U) => (F.obj (op A)).map q) := bifunctor_targets_heq e
example (F G : Cᵒᵖ ⥤ Y ⥤ D) (e : G = F) {A B : C} {T U : Y} (f : A ⟶ B) (q : T ⟶ U) :
    (G.map f.op).app T ≫ (G.obj (op A)).map q =
      (G.obj (op B)).map q ≫ (G.map f.op).app U :=
  by cases e; exact ((F.map f.op).naturality q).symm
end CategoryTheory.Functor.FunctorEqualityTransportTests
