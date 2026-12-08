/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofinalIndex
public import MathlibExt.Algebra.Homology.AdjointKInjectiveTransport
public import MathlibExt.Algebra.Homology.InverseSystemInjectiveModels
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Exact cofinal restriction and actual system-model preservation

Native adjunction whiskering turns the original index/ceiling adjunction
into an adjunction on inverse systems. Its left functor extends a system
by the actual ceiling indices, and its right functor restricts by the
original cofinal indices. Pointwise native evaluation earns exactness of
both functors.

The existing additive cochain adjunction and K-injective transport theorem
therefore preserves actual system K-injective models under cofinal
restriction. No desired restricted model, K-injectivity conclusion or
cofinal limit isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.SequentialCofinalReindexing

universe uC vC

variable (u : SequentialCofinalIndex) {C : Type uC} [Category.{vC} C] [Abelian C]

def restriction : (ℕᵒᵖ ⥤ C) ⥤ (ℕᵒᵖ ⥤ C) :=
  (Functor.whiskeringLeft ℕᵒᵖ ℕᵒᵖ C).obj u.functor
def extension : (ℕᵒᵖ ⥤ C) ⥤ (ℕᵒᵖ ⥤ C) :=
  (Functor.whiskeringLeft ℕᵒᵖ ℕᵒᵖ C).obj u.ceilingFunctor

def adjunction : extension u (C := C) ⊣ restriction u (C := C) :=
  u.adjunction.whiskerLeft C

instance extension_preservesFiniteLimits : PreservesFiniteLimits (extension u (C := C)) :=
  preservesFiniteLimits_of_evaluation _ (fun n => by
    change PreservesFiniteLimits ((evaluation ℕᵒᵖ C).obj (u.ceilingFunctor.obj n))
    infer_instance)
instance extension_preservesFiniteColimits : PreservesFiniteColimits (extension u (C := C)) :=
  preservesFiniteColimits_of_evaluation _ (fun n => by
    change PreservesFiniteColimits ((evaluation ℕᵒᵖ C).obj (u.ceilingFunctor.obj n))
    infer_instance)
instance restriction_preservesFiniteLimits : PreservesFiniteLimits (restriction u (C := C)) :=
  preservesFiniteLimits_of_evaluation _ (fun n => by
    change PreservesFiniteLimits ((evaluation ℕᵒᵖ C).obj (u.functor.obj n))
    infer_instance)
instance restriction_preservesFiniteColimits : PreservesFiniteColimits (restriction u (C := C)) :=
  preservesFiniteColimits_of_evaluation _ (fun n => by
    change PreservesFiniteColimits ((evaluation ℕᵒᵖ C).obj (u.functor.obj n))
    infer_instance)

instance extension_additive : (extension u (C := C)).Additive := by
  dsimp only [extension]
  infer_instance
instance restriction_additive : (restriction u (C := C)).Additive := by
  dsimp only [restriction]
  infer_instance

abbrev complexes := (restriction u (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)

/-- This uses the actual exact ceiling left adjoint and the original
cochain adjunction transport, rather than a supplied output model. -/
theorem map_isKInjective (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective] :
    ((complexes u).obj I).IsKInjective :=
  AdjointKInjectiveTransport.map_isKInjective (adjunction u) I

@[simp]
theorem degree_obj (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (q : ℤ) (n : ℕ) :
    (((complexes u).obj I).X q).obj (Opposite.op n) = (I.X q).obj (Opposite.op (u.index n)) := rfl

theorem tower_complexes (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    InverseSystemInjectiveModels.tower ((complexes u).obj I) =
      u.functor ⋙ InverseSystemInjectiveModels.tower I := rfl

theorem towerMap_complexes {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (f : I ⟶ J) :
    InverseSystemInjectiveModels.towerMap ((complexes u).map f) =
      Functor.whiskerLeft u.functor (InverseSystemInjectiveModels.towerMap f) := rfl

end CochainComplex.SequentialCofinalReindexing
