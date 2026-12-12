/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Functor.EvaluationPresentations
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Fin.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Actual presentation maps of a two-object diagram

The index category is the ordered pair 0≤1, with its nonidentity arrow. The diagram is
constant Bool. The two coordinates are negation and identity, so their recovery has different
values. Their actual isomorphisms earn monicity of the product presentation and epicity of the
coproduct presentation; naturality uses the genuinely nonidentity negation diagram map.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.CategoryTheory.Functor.EvaluationPresentationsClients

abbrev I := Fin 2
abbrev F : I ⥤ Type := (CategoryTheory.Functor.const I).obj Bool
abbrev A : I → Type := fun _ => Bool

/-- Negation is an actual involutive isomorphism of Bool. -/
def negation : Bool ≅ Bool where
  hom := ↾not
  inv := ↾not
  hom_inv_id := by ext b; cases b <;> rfl
  inv_hom_id := by ext b; cases b <;> rfl

def coordinateIso (k : I) : Bool ≅ Bool := if k = 0 then negation else Iso.refl Bool

def e (k : I) : F.obj k ⟶ A k := (coordinateIso k).hom

abbrev productMap := CategoryTheory.Functor.evaluationProductMap F A e
abbrev coproductMap := CategoryTheory.Functor.evaluationCoproductMap F A e

example : (productMap.app 0 ≫
    ((CategoryTheory.Limits.Pi.π (fun k => (evaluationRightAdjoint Type k).obj (A k)) 0).app 0 ≫
      (evaluationAdjunctionLeft Type (0 : I)).counit.app (A 0))) true = false := by
  have h := CategoryTheory.Functor.evaluationProductMap_recover F A e (0 : I)
  exact (congrArg (fun f : Bool ⟶ Bool => f true) h).trans (by rfl)

example : (productMap.app 1 ≫
    ((CategoryTheory.Limits.Pi.π (fun k => (evaluationRightAdjoint Type k).obj (A k)) 1).app 1 ≫
      (evaluationAdjunctionLeft Type (1 : I)).counit.app (A 1))) true = true := by
  have h := CategoryTheory.Functor.evaluationProductMap_recover F A e (1 : I)
  exact (congrArg (fun f : Bool ⟶ Bool => f true) h).trans (by rfl)

example : (((evaluationAdjunctionRight Type (0 : I)).unit.app (A 0) ≫
    (CategoryTheory.Limits.Sigma.ι (fun k => (evaluationLeftAdjoint Type k).obj (A k)) 0).app 0) ≫
      coproductMap.app 0) true = false := by
  have h := CategoryTheory.Functor.evaluationCoproductMap_recover F A e (0 : I)
  exact (congrArg (fun f : Bool ⟶ Bool => f true) h).trans (by rfl)

example : (((evaluationAdjunctionRight Type (1 : I)).unit.app (A 1) ≫
    (CategoryTheory.Limits.Sigma.ι (fun k => (evaluationLeftAdjoint Type k).obj (A k)) 1).app 1) ≫
      coproductMap.app 1) true = true := by
  have h := CategoryTheory.Functor.evaluationCoproductMap_recover F A e (1 : I)
  exact (congrArg (fun f : Bool ⟶ Bool => f true) h).trans (by rfl)

local instance : ∀ k : I, Mono (e k) := fun k => by
  dsimp only [e]
  infer_instance

local instance : ∀ k : I, @Epi Type _ (A k) (F.obj k) (e k) := fun k => by
  dsimp only [e]
  infer_instance

example : Mono productMap := by infer_instance

example : Epi coproductMap := by infer_instance

/-- Negation is also a nonidentity map of the entire diagram. -/
def φ : F ⟶ F := (CategoryTheory.Functor.const I).map (↾not : Bool ⟶ Bool)

def a (k : I) : A k ⟶ A k := ↾not

lemma coordinate_square (k : I) : φ.app k ≫ e k = e k ≫ a k := by
  by_cases hk : k = 0
  · simp only [e, coordinateIso, hk, ite_eq_left]
    ext b; cases b <;> rfl
  · simp only [e, coordinateIso, hk]
    ext b; cases b <;> rfl

example : φ ≫ productMap = productMap ≫
    CategoryTheory.Limits.Pi.map (fun k => (evaluationRightAdjoint Type k).map (a k)) :=
  CategoryTheory.Functor.evaluationProductMap_naturality e e φ a coordinate_square

example : CategoryTheory.Limits.Sigma.map
    (fun k => (evaluationLeftAdjoint Type k).map (a k)) ≫ coproductMap =
    coproductMap ≫ φ := by
  have hw (k : I) : a k ≫ e k = e k ≫ φ.app k := by
    change φ.app k ≫ e k = e k ≫ a k
    exact coordinate_square k
  exact CategoryTheory.Functor.evaluationCoproductMap_naturality
    (I := I) (C := Type) (F := F) (G := F) (A := A) (B := A) e e φ a hw

example (k : I) : productMap ≫
    Pi.π (fun j => (evaluationRightAdjoint Type j).obj (A j)) k ≫
      (evaluationRightAdjoint Type k).map (a k) =
    (evaluationAdjunctionLeft Type k).unit.app F ≫
      (evaluationRightAdjoint Type k).map (e k) ≫
        (evaluationRightAdjoint Type k).map (a k) := by
  simp

example (k : I) :
    Sigma.ι (fun j => (evaluationLeftAdjoint Type j).obj (A j)) k ≫ coproductMap ≫ φ =
      (evaluationLeftAdjoint Type k).map (e k) ≫
        (evaluationAdjunctionRight Type k).counit.app F ≫ φ := by
  simp

example : φ.app (0 : I) true ≠ true := by
  change false ≠ true
  decide

end MathlibExtTest.CategoryTheory.Functor.EvaluationPresentationsClients
