/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.CategoryTheory.Functor.WholeMappingTransport
public import MathlibExt.CategoryTheory.Functor.BifunctorTransport
public import Batteries.Tactic.Lint

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 512
noncomputable section
universe uC vC uD vD uY vY

namespace MathlibExtTest.WholeMappingTransport
open CategoryTheory Opposite Functor.WholeMappingTransport
variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]

section Source
variable (F : Cᵒᵖ ⥤ D) (E : C → D) (e : E = fun A => F.obj (op A))
  (m : ∀ A B : C, (A ⟶ B) → (E B ⟶ E A))
  (hm : HEq m (fun (A B : C) (j : A ⟶ B) => F.map j.op))

example (A : C) : m A A (𝟙 A) = 𝟙 (E A) := source_id F E e m hm A

example {A M B : C} (k : A ⟶ M) (r : M ⟶ B) :
    m A B (k ≫ r) = m M B r ≫ m A M k := source_comp F E e m hm k r

example {A M B : C} (k : A ⟶ M) (r : M ⟶ B) (f : A ⟶ B) (h : k ≫ r = f) :
    m A B f = m M B r ≫ m A M k := source_fac F E e m hm k r f h
end Source

example {Y : Type uY} [Category.{vY} Y]
    (F : Cᵒᵖ ⥤ Y ⥤ D) (E : C → Y → D)
    (e : E = fun A T => (F.obj (op A)).obj T)
    (s : ∀ A B : C, (A ⟶ B) → ∀ T : Y, E B T ⟶ E A T)
    (t : ∀ (A : C) (T U : Y), (T ⟶ U) → (E A T ⟶ E A U))
    (hs : HEq s (fun (A B : C) (j : A ⟶ B) (T : Y) => (F.map j.op).app T))
    (ht : HEq t (fun (A : C) (T U : Y) (p : T ⟶ U) => (F.obj (op A)).map p))
    {A B : C} {T U : Y} (j : A ⟶ B) (p : T ⟶ U) :
    s A B j T ≫ t A T U p = t B T U p ≫ s A B j U :=
  (CategoryTheory.Functor.BifunctorTransport.source_target F E e s t hs ht j p).symm

end MathlibExtTest.WholeMappingTransport

#check CategoryTheory.Functor.WholeMappingTransport.source_id
#check CategoryTheory.Functor.WholeMappingTransport.source_comp
#check CategoryTheory.Functor.WholeMappingTransport.source_fac
#print axioms CategoryTheory.Functor.WholeMappingTransport.source_id
#print axioms CategoryTheory.Functor.WholeMappingTransport.source_comp
#print axioms CategoryTheory.Functor.WholeMappingTransport.source_fac
#lint only unusedArguments in MathlibExt.CategoryTheory.Functor.WholeMappingTransport
