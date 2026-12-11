/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado

module

public import MathlibExt.CategoryTheory.Functor.FunctorEqualityTransport
public import MathlibExt.CategoryTheory.Functor.WholeMappingTransport
public import MathlibExt.CategoryTheory.Functor.BifunctorTransport
public import Batteries.Tactic.Lint

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 512
noncomputable section
universe uC vC uD vD uY vY

namespace FunctorEqualityTransportLegacyOwner
open CategoryTheory Opposite Functor.FunctorEqualityTransport
variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]

example (F G : C ⥤ D) (e : G = F) : G = F := e
example (F G : C ⥤ D) (e : G = F) : (fun A : C => G.obj A) = F.obj := objects_eq e
example (F G : C ⥤ D) (e : G = F) :
    HEq (fun (A B : C) (f : A ⟶ B) => G.map f)
      (fun (A B : C) (f : A ⟶ B) => F.map f) := maps_heq e

example (F G : Cᵒᵖ ⥤ D) (e : G = F) :
    (fun A : C => G.obj (op A)) = (fun A : C => F.obj (op A)) :=
  source_objects_eq e
example (F G : Cᵒᵖ ⥤ D) (e : G = F) :
    HEq (fun (A B : C) (j : A ⟶ B) => G.map j.op)
      (fun (A B : C) (j : A ⟶ B) => F.map j.op) := source_maps_heq e

/-- The legacy importer uses the caller's equality between supplied functors. -/
example (F G : C ⥤ D) (e : G = F) : G = F := by
  fail_if_success have _h : G = F := rfl
  exact e

example (F G : Cᵒᵖ ⥤ D) (e : G = F) {A M B : C}
    (k : A ⟶ M) (r : M ⟶ B) (f : A ⟶ B) (h : k ≫ r = f) :
    F.map f.op = F.map r.op ≫ F.map k.op :=
  Functor.WholeMappingTransport.source_fac G (fun A => F.obj (op A))
    (source_objects_eq e).symm
    (fun (A B : C) (j : A ⟶ B) => F.map j.op) (source_maps_heq e).symm k r f h

variable {Y : Type uY} [Category.{vY} Y]
example (F G : Cᵒᵖ ⥤ Y ⥤ D) (e : G = F) :
    (fun (A : C) (T : Y) => (G.obj (op A)).obj T) =
      (fun (A : C) (T : Y) => (F.obj (op A)).obj T) := bifunctor_objects_eq e
example (F G : Cᵒᵖ ⥤ Y ⥤ D) (e : G = F) :
    HEq (fun (A B : C) (j : A ⟶ B) (T : Y) => (G.map j.op).app T)
      (fun (A B : C) (j : A ⟶ B) (T : Y) => (F.map j.op).app T) :=
  bifunctor_sources_heq e
example (F G : Cᵒᵖ ⥤ Y ⥤ D) (e : G = F) :
    HEq (fun (A : C) (T U : Y) (p : T ⟶ U) => (G.obj (op A)).map p)
      (fun (A : C) (T U : Y) (p : T ⟶ U) => (F.obj (op A)).map p) :=
  bifunctor_targets_heq e

example (F G : Cᵒᵖ ⥤ Y ⥤ D) (e : G = F) {A B : C} {T U : Y} (j : A ⟶ B) (p : T ⟶ U) :
    (F.map j.op).app T ≫ (F.obj (op A)).map p =
      (F.obj (op B)).map p ≫ (F.map j.op).app U :=
  (Functor.BifunctorTransport.source_target G
    (fun (A : C) (T : Y) => (F.obj (op A)).obj T) (bifunctor_objects_eq e).symm
    (fun (A B : C) (j : A ⟶ B) (T : Y) => (F.map j.op).app T)
    (fun (A : C) (T U : Y) (p : T ⟶ U) => (F.obj (op A)).map p)
    (bifunctor_sources_heq e).symm (bifunctor_targets_heq e).symm j p).symm

end FunctorEqualityTransportLegacyOwner

#check CategoryTheory.Functor.FunctorEqualityTransport.objects_eq
#check CategoryTheory.Functor.FunctorEqualityTransport.maps_heq
#check CategoryTheory.Functor.FunctorEqualityTransport.source_objects_eq
#check CategoryTheory.Functor.FunctorEqualityTransport.source_maps_heq
#check CategoryTheory.Functor.FunctorEqualityTransport.bifunctor_objects_eq
#check CategoryTheory.Functor.FunctorEqualityTransport.bifunctor_sources_heq
#check CategoryTheory.Functor.FunctorEqualityTransport.bifunctor_targets_heq
#print axioms CategoryTheory.Functor.FunctorEqualityTransport.objects_eq
#print axioms CategoryTheory.Functor.FunctorEqualityTransport.maps_heq
#print axioms CategoryTheory.Functor.FunctorEqualityTransport.source_objects_eq
#print axioms CategoryTheory.Functor.FunctorEqualityTransport.source_maps_heq
#print axioms CategoryTheory.Functor.FunctorEqualityTransport.bifunctor_objects_eq
#print axioms CategoryTheory.Functor.FunctorEqualityTransport.bifunctor_sources_heq
#print axioms CategoryTheory.Functor.FunctorEqualityTransport.bifunctor_targets_heq
#lint only unusedArguments in MathlibExt.CategoryTheory.Functor.FunctorEqualityTransport
