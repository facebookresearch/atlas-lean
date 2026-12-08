/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialConnecting
public import MathlibExt.Algebra.Homology.SequentialTailNativeOne
public import MathlibExt.Algebra.Homology.SequentialCofinalLimitMaps

/-!
# Actual inverse-tower connecting maps commute with finite tail restriction

The original native first-derived-limit map is obtained from the actual
tail difference-cokernel map and the published native R1lim quotient
isomorphisms. Its projection is the original product selection.

For a short exact tower system, the original snake pullback lifts remain
actual lifts after product selection. The existing native lift equation
therefore proves tail naturality of the actual connecting map. No new
snake or derived-limit engine, ML hypothesis or desired connecting square
is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex

namespace CategoryTheory.Limits.SequentialTailConnecting

universe u v

variable (k : ℕ) {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

def derivedMap (A : ℕᵒᵖ ⥤ C) :
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj A ⟶
      ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj (SequentialTailDifference.tail k A) :=
  (sequentialLimOneIsoRightDerived A).hom ≫ SequentialTailDifference.limOneMap k A ≫
    (sequentialLimOneIsoRightDerived (SequentialTailDifference.tail k A)).inv

@[reassoc]
theorem derivedMap_projection (A : ℕᵒᵖ ⥤ C) : sequentialRightDerivedOneπ A ≫ derivedMap k A =
    SequentialTailDifference.selection k A ≫ sequentialRightDerivedOneπ (SequentialTailDifference.tail k A) := by
  simp only [derivedMap, sequentialRightDerivedOneπ, Category.assoc, Iso.inv_hom_id_assoc]
  rw [SequentialTailDifference.limOneMap_projection_assoc]
  rfl

@[reassoc]
theorem limit_toProduct (A : ℕᵒᵖ ⥤ C) :
    limit.pre A (SequentialCofinalIndex.tail k).functor ≫
        sequentialLimitToProduct (SequentialTailDifference.tail k A) =
      sequentialLimitToProduct A ≫ SequentialTailDifference.selection k A := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, sequentialLimitToProduct_π, limit.pre_π,
    Category.assoc, SequentialTailDifference.selection_π, sequentialLimitToProduct_π]
  rfl

def system (S : ShortComplex (ℕᵒᵖ ⥤ C)) :=
  S.map (SequentialCofinalReindexing.restriction (SequentialCofinalIndex.tail k))

theorem system_shortExact (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    (system k S).ShortExact := hS.map_of_exact _

/-- The existing actual snake lift equation gives the native connecting
law for the original selected product and limit maps. -/
@[reassoc]
theorem connecting (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    SequentialConnecting.connecting S hS ≫ derivedMap k S.X₁ =
      limit.pre S.X₃ (SequentialCofinalIndex.tail k).functor ≫
        SequentialConnecting.connecting (system k S) (system_shortExact k S hS) := by
  let s := SequentialConnecting.snakeInput S hS
  let x₃ := pullback.snd s.L₁.g s.v₀₁.τ₃ ≫ limit.pre S.X₃ (SequentialCofinalIndex.tail k).functor
  let x₂ := pullback.fst s.L₁.g s.v₀₁.τ₃ ≫ SequentialTailDifference.selection k S.X₂
  let x₁ := s.φ₁ ≫ SequentialTailDifference.selection k S.X₁
  have h₂ : x₂ ≫ sequentialProductMap (system k S).g =
      x₃ ≫ sequentialLimitToProduct (system k S).X₃ := by
    dsimp only [x₂, x₃]
    rw [Category.assoc, ← SequentialTailDifference.selection_naturality,
      ← Category.assoc, pullback.condition]
    change (pullback.snd s.L₁.g s.v₀₁.τ₃ ≫ sequentialLimitToProduct S.X₃) ≫
      SequentialTailDifference.selection k S.X₃ = _
    rw [Category.assoc, ← limit_toProduct, ← Category.assoc]
  have h₁ : x₁ ≫ sequentialProductMap (system k S).f =
      x₂ ≫ sequentialDifference (system k S).X₂ := by
    dsimp only [x₁, x₂]
    rw [Category.assoc, ← SequentialTailDifference.selection_naturality, ← Category.assoc]
    change (s.φ₁ ≫ s.L₂.f) ≫ SequentialTailDifference.selection k S.X₂ = _
    rw [s.φ₁_L₂_f]
    change (pullback.fst s.L₁.g s.v₀₁.τ₃ ≫ sequentialDifference S.X₂) ≫
      SequentialTailDifference.selection k S.X₂ = _
    rw [Category.assoc, SequentialTailDifference.difference_selection, ← Category.assoc]
  have hδ := SequentialConnecting.connecting_eq_of_product_lifts
    (system k S) (system_shortExact k S hS) x₃ x₂ x₁ h₂ h₁
  apply (cancel_epi (pullback.snd s.L₁.g s.v₀₁.τ₃)).1
  change pullback.snd s.L₁.g s.v₀₁.τ₃ ≫ s.δ ≫ derivedMap k S.X₁ = _
  rw [← Category.assoc, s.snd_δ, Category.assoc, derivedMap_projection]
  exact hδ.symm

section Invertibility

variable [HasDerivedCategory C] [HasDerivedCategory (ℕᵒᵖ ⥤ C)]

instance derivedMap_isIso (A : ℕᵒᵖ ⥤ C) : IsIso (derivedMap k A) := by
  haveI := SequentialTailNativeOne.limOneMap_isIso k A
  dsimp only [derivedMap]
  infer_instance

end Invertibility

end CategoryTheory.Limits.SequentialTailConnecting
