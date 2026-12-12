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
# Literal original bifunctor objects and maps through whole Eq/HEq

All given source/target maps and the whole object function are tied to the
actual original bifunctor. Its laws build a genuine bifunctor on the literal
endpoint functions before any native limit objects are supplied.
-/
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 512
noncomputable section
universe uC vC uY vY uD vD
open CategoryTheory Opposite
namespace CategoryTheory.Functor.BifunctorTransport
variable {C : Type uC} [Category.{vC} C] {Y : Type uY} [Category.{vY} Y]
  {D : Type uD} [Category.{vD} D]
/-- Original source identity on every literal target endpoint. -/
theorem source_id
    (F : Cᵒᵖ ⥤ Y ⥤ D) (E : C → Y → D)
    (e : E = fun A T => (F.obj (op A)).obj T)
    (s : ∀ A B : C, (A ⟶ B) → ∀ T : Y, E B T ⟶ E A T)
    (hs : HEq s (fun (A B : C) (j : A ⟶ B) (T : Y) => (F.map j.op).app T))
    (A : C) (T : Y) : s A A (𝟙 A) T = 𝟙 (E A T) := by
  cases e
  have hs' : s = (fun (A B : C) (j : A ⟶ B) (T : Y) => (F.map j.op).app T) := eq_of_heq hs
  cases hs'
  exact congrArg (fun a => a.app T) (F.map_id (op A))

/-- Original contravariant source composition on every literal target endpoint. -/
theorem source_comp
    (F : Cᵒᵖ ⥤ Y ⥤ D) (E : C → Y → D)
    (e : E = fun A T => (F.obj (op A)).obj T)
    (s : ∀ A B : C, (A ⟶ B) → ∀ T : Y, E B T ⟶ E A T)
    (hs : HEq s (fun (A B : C) (j : A ⟶ B) (T : Y) => (F.map j.op).app T))
    {A B M : C} (f : A ⟶ M) (g : M ⟶ B) (T : Y) :
    s A B (f ≫ g) T = s M B g T ≫ s A M f T := by
  cases e
  have hs' : s = (fun (A B : C) (j : A ⟶ B) (T : Y) => (F.map j.op).app T) := eq_of_heq hs
  cases hs'
  exact congrArg (fun a => a.app T) (F.map_comp g.op f.op)

/-- Original target identity on the literal whole object function. -/
theorem target_id
    (F : Cᵒᵖ ⥤ Y ⥤ D) (E : C → Y → D)
    (e : E = fun A T => (F.obj (op A)).obj T)
    (t : ∀ (A : C) (T U : Y), (T ⟶ U) → (E A T ⟶ E A U))
    (ht : HEq t (fun (A : C) (T U : Y) (p : T ⟶ U) => (F.obj (op A)).map p))
    (A : C) (T : Y) : t A T T (𝟙 T) = 𝟙 (E A T) := by
  cases e
  have ht' : t = (fun (A : C) (T U : Y) (p : T ⟶ U) => (F.obj (op A)).map p) := eq_of_heq ht
  cases ht'
  exact (F.obj (op A)).map_id T

/-- Original covariant target composition on the literal whole object function. -/
theorem target_comp
    (F : Cᵒᵖ ⥤ Y ⥤ D) (E : C → Y → D)
    (e : E = fun A T => (F.obj (op A)).obj T)
    (t : ∀ (A : C) (T U : Y), (T ⟶ U) → (E A T ⟶ E A U))
    (ht : HEq t (fun (A : C) (T U : Y) (p : T ⟶ U) => (F.obj (op A)).map p))
    (A : C) {T U Z : Y} (f : T ⟶ U) (g : U ⟶ Z) :
    t A T Z (f ≫ g) = t A T U f ≫ t A U Z g := by
  cases e
  have ht' : t = (fun (A : C) (T U : Y) (p : T ⟶ U) => (F.obj (op A)).map p) := eq_of_heq ht
  cases ht'
  exact (F.obj (op A)).map_comp f g

/-- The whole original source/target map families give their actual naturality square. -/
theorem source_target
    (F : Cᵒᵖ ⥤ Y ⥤ D) (E : C → Y → D)
    (e : E = fun A T => (F.obj (op A)).obj T)
    (s : ∀ A B : C, (A ⟶ B) → ∀ T : Y, E B T ⟶ E A T)
    (t : ∀ (A : C) (T U : Y), (T ⟶ U) → (E A T ⟶ E A U))
    (hs : HEq s (fun (A B : C) (j : A ⟶ B) (T : Y) => (F.map j.op).app T))
    (ht : HEq t (fun (A : C) (T U : Y) (p : T ⟶ U) => (F.obj (op A)).map p))
    {A B : C} {T U : Y} (f : A ⟶ B) (g : T ⟶ U) :
    t B T U g ≫ s A B f U = s A B f T ≫ t A T U g := by
  cases e
  have hs' : s = (fun (A B : C) (j : A ⟶ B) (T : Y) => (F.map j.op).app T) := eq_of_heq hs
  have ht' : t = (fun (A : C) (T U : Y) (p : T ⟶ U) => (F.obj (op A)).map p) := eq_of_heq ht
  cases hs'
  cases ht'
  exact (F.map f.op).naturality g

/-- Construct a genuine bifunctor on the same literal object and given-map families. -/
def ofMaps
    (F : Cᵒᵖ ⥤ Y ⥤ D) (E : C → Y → D)
    (e : E = fun A T => (F.obj (op A)).obj T)
    (s : ∀ A B : C, (A ⟶ B) → ∀ T : Y, E B T ⟶ E A T)
    (t : ∀ (A : C) (T U : Y), (T ⟶ U) → (E A T ⟶ E A U))
    (hs : HEq s (fun (A B : C) (j : A ⟶ B) (T : Y) => (F.map j.op).app T))
    (ht : HEq t (fun (A : C) (T U : Y) (p : T ⟶ U) => (F.obj (op A)).map p)) : Cᵒᵖ ⥤ Y ⥤ D where
  obj A :=
    { obj T := E A.unop T
      map p := t A.unop _ _ p
      map_id T := target_id F E e t ht A.unop T
      map_comp p q := target_comp F E e t ht A.unop p q }
  map p :=
    { app T := s _ _ p.unop T
      naturality := by
        intro T U q
        exact source_target F E e s t hs ht p.unop q }
  map_id A := by
    apply NatTrans.ext
    funext T
    exact source_id F E e s hs A.unop T
  map_comp p q := by
    apply NatTrans.ext
    funext T
    exact source_comp F E e s hs q.unop p.unop T

/-- The WHOLE constructed bifunctor is the SAME actual original bifunctor. -/
theorem ofMaps_eq
    (F : Cᵒᵖ ⥤ Y ⥤ D) (E : C → Y → D)
    (e : E = fun A T => (F.obj (op A)).obj T)
    (s : ∀ A B : C, (A ⟶ B) → ∀ T : Y, E B T ⟶ E A T)
    (t : ∀ (A : C) (T U : Y), (T ⟶ U) → (E A T ⟶ E A U))
    (hs : HEq s (fun (A B : C) (j : A ⟶ B) (T : Y) => (F.map j.op).app T))
    (ht : HEq t (fun (A : C) (T U : Y) (p : T ⟶ U) => (F.obj (op A)).map p)) :
    ofMaps F E e s t hs ht = F := by
  cases e
  have hs' : s = (fun (A B : C) (j : A ⟶ B) (T : Y) => (F.map j.op).app T) := eq_of_heq hs
  have ht' : t = (fun (A : C) (T U : Y) (p : T ⟶ U) => (F.obj (op A)).map p) := eq_of_heq ht
  cases hs'
  cases ht'
  rfl
end CategoryTheory.Functor.BifunctorTransport
