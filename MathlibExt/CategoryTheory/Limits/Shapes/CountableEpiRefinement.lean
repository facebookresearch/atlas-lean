/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# One epimorphic refinement of a countable family of covers

Exact countable products send a family of epimorphisms onto a fixed object to
an epimorphism of products. Pulling it back along the diagonal gives one cover
with a compatible map to every original cover.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Limits.CountableEpiRefinement

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    [HasExactLimitsOfShape (Discrete ℕ) C] {U : C}
    (P : ℕ → C) (e : ∀ n, P n ⟶ U) [∀ n, Epi (e n)]

def familyMap : Discrete.functor P ⟶ Discrete.functor (fun _ : ℕ => U) :=
  Discrete.natTrans (fun n => e n.as)

instance familyMap_epi : Epi (familyMap P e) := by
  haveI (n : Discrete ℕ) : Epi ((familyMap P e).app n) := by
    change Epi (e n.as)
    infer_instance
  infer_instance

def productMap : limit (Discrete.functor P) ⟶
    limit (Discrete.functor (fun _ : ℕ => U)) :=
  (lim (J := Discrete ℕ) (C := C)).map (familyMap P e)

instance productMap_epi : Epi (productMap P e) := by
  change Epi ((lim (J := Discrete ℕ) (C := C)).map (familyMap P e))
  infer_instance

def diagonal : U ⟶ limit (Discrete.functor (fun _ : ℕ => U)) :=
  limit.lift _ (Cone.mk U (Discrete.natTrans (fun _ => 𝟙 U)))

@[reassoc]
theorem diagonal_projection (n : ℕ) :
    diagonal (U := U) ≫ limit.π (Discrete.functor (fun _ : ℕ => U)) ⟨n⟩ = 𝟙 U :=
  limit.lift_π _ _ _

def obj : C := pullback (productMap P e) (diagonal (U := U))

def projection : obj P e ⟶ U :=
  pullback.snd (productMap P e) (diagonal (U := U))

instance projection_epi : Epi (projection P e) := by
  change Epi (pullback.snd (productMap P e) (diagonal (U := U)))
  infer_instance

def coordinate (n : ℕ) : obj P e ⟶ P n :=
  pullback.fst (productMap P e) (diagonal (U := U)) ≫ limit.π (Discrete.functor P) ⟨n⟩

/-- Each original cover map is recovered from the same new epimorphism. -/
@[reassoc]
theorem coordinate_projection (n : ℕ) : coordinate P e n ≫ e n = projection P e := by
  have h := congrArg
    (fun f => f ≫ limit.π (Discrete.functor (fun _ : ℕ => U)) ⟨n⟩)
    (pullback.condition (f := productMap P e) (g := diagonal (U := U)))
  simpa only [coordinate, projection, productMap, Category.assoc, limMap_π,
    familyMap, diagonal_projection, Category.comp_id] using h

end CategoryTheory.Limits.CountableEpiRefinement
