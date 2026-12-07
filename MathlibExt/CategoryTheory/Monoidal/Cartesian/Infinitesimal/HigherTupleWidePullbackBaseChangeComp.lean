/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackBaseChange
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackBaseChange
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Iterated base change of wide limits of higher tuples

Vertical pasting identifies two successive wide tuple base changes with the direct base
change. The identifications record the final base and the projections to the original
factors, even when the independently chosen direct pullbacks use different objects.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (k n : ℕ)

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {J : Type w} {B₀ B₁ B₂ : CommRingObjCat C} {R₀ R₁ R₂ R₃ : J → CommRingObjCat C}
  {f₀ : ∀ j, R₀ j ⟶ B₀} {f₁ : ∀ j, R₁ j ⟶ B₁} {f₂ : ∀ j, R₂ j ⟶ B₂}
  {f₃ : ∀ j, R₃ j ⟶ B₂} {g₁ : B₁ ⟶ B₀} {g₂ : B₂ ⟶ B₁}
  (a₁ : ∀ j, R₁ j ⟶ R₀ j) (a₂ : ∀ j, R₂ j ⟶ R₁ j) (a₃ : ∀ j, R₃ j ⟶ R₀ j)
  (h₁ : ∀ j, (a₁ j).hom ≫ (f₀ j).hom = (f₁ j).hom ≫ g₁.hom)
  (h₂ : ∀ j, (a₂ j).hom ≫ (f₁ j).hom = (f₂ j).hom ≫ g₂.hom)
  (h₃ : ∀ j, (a₃ j).hom ≫ (f₀ j).hom = (f₃ j).hom ≫ (g₂ ≫ g₁).hom)
  (l₁ : ∀ j, IsLimit (PullbackCone.mk (a₁ j).hom (f₁ j).hom (h₁ j)))
  (l₂ : ∀ j, IsLimit (PullbackCone.mk (a₂ j).hom (f₂ j).hom (h₂ j)))
  (l₃ : ∀ j, IsLimit (PullbackCone.mk (a₃ j).hom (f₃ j).hom (h₃ j)))
  [HasProduct (fun _ : Fin n ↦ B₀.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B₀.X)]
  [HasTupleEqualizer[B₀.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ B₁.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B₁.X)]
  [HasTupleEqualizer[B₁.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ B₂.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B₂.X)]
  [HasTupleEqualizer[B₂.X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (R₀ j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R₀ j).X)] [∀ j, HasTupleEqualizer[(R₀ j).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (R₁ j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R₁ j).X)] [∀ j, HasTupleEqualizer[(R₁ j).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (R₂ j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R₂ j).X)] [∀ j, HasTupleEqualizer[(R₂ j).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (R₃ j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R₃ j).X)] [∀ j, HasTupleEqualizer[(R₃ j).X,k,n]]
  (s₀ : WidePullbackCone (fun j ↦ map k n (f₀ j))) (hs₀ : IsLimit s₀)
  (s₁ : WidePullbackCone (fun j ↦ map k n (f₁ j))) (hs₁ : IsLimit s₁)
  (s₂ : WidePullbackCone (fun j ↦ map k n (f₂ j))) (hs₂ : IsLimit s₂)
  (s₃ : WidePullbackCone (fun j ↦ map k n (f₃ j))) (hs₃ : IsLimit s₃)

local notation "m₁" => toOriginal k n f₀ g₁ a₁ f₁ h₁ s₀ hs₀ s₁
local notation "m₂" => toOriginal k n f₁ g₂ a₂ f₂ h₂ s₁ hs₁ s₂
local notation "m₃" => toOriginal k n f₀ (g₂ ≫ g₁) a₃ f₃ h₃ s₀ hs₀ s₃

include l₁ l₂ hs₂ in
private theorem successiveTuplePullback :
    IsPullback (m₂ ≫ m₁) s₂.base s₀.base (map k n (g₂ ≫ g₁)) := by
  rw [map_comp]
  exact IsPullback.of_isLimit (pasteVertIsPullback rfl
    (pastedLimit k n f₀ g₁ a₁ f₁ h₁ l₁ s₀ hs₀ s₁ hs₁)
    (pastedLimit k n f₁ g₂ a₂ f₂ h₂ l₂ s₁ hs₁ s₂ hs₂))

/-- For supplied binary carrier limits on each factor at the two successive base changes and
at the composite, the chosen wide limits of higher tuples over the final base are isomorphic.
The comparison in each direction preserves the final base and the projections to the original
factors, using the two factor projections in succession on the iterated side. The base equations
also apply to an empty family. No binary carrier limit of a total wide point is required. -/
def widePullbackTupleIteratedBaseChangeIso : {e : s₂.pt ≅ s₃.pt //
    (e.hom ≫ s₃.base = s₂.base) ∧ (e.inv ≫ s₂.base = s₃.base) ∧
    ∀ j,
      (e.hom ≫ s₃.π j ≫ map k n (a₃ j) = s₂.π j ≫ map k n (a₂ j) ≫ map k n (a₁ j)) ∧
      (e.inv ≫ s₂.π j ≫ map k n (a₂ j) ≫ map k n (a₁ j) = s₃.π j ≫ map k n (a₃ j))} := by
  let iterated := (successiveTuplePullback k n a₁ a₂ h₁ h₂ l₁ l₂ s₀ hs₀ s₁ hs₁ s₂ hs₂).isLimit
  let direct := pastedLimit k n f₀ (g₂ ≫ g₁) a₃ f₃ h₃ l₃ s₀ hs₀ s₃ hs₃
  let e : s₂.pt ≅ s₃.pt := iterated.conePointUniqueUpToIso direct
  have homLeft : e.hom ≫ m₃ = m₂ ≫ m₁ :=
    IsLimit.conePointUniqueUpToIso_hom_comp iterated direct WalkingCospan.left
  have invLeft : e.inv ≫ (m₂ ≫ m₁) = m₃ :=
    IsLimit.conePointUniqueUpToIso_inv_comp iterated direct WalkingCospan.left
  refine ⟨e, IsLimit.conePointUniqueUpToIso_hom_comp iterated direct WalkingCospan.right,
    IsLimit.conePointUniqueUpToIso_inv_comp iterated direct WalkingCospan.right, ?_⟩
  intro j
  have fst₁ := toOriginal_π k n f₀ g₁ a₁ f₁ h₁ s₀ hs₀ s₁ j
  have fst₂ := toOriginal_π k n f₁ g₂ a₂ f₂ h₂ s₁ hs₁ s₂ j
  have fst₃ := toOriginal_π k n f₀ (g₂ ≫ g₁) a₃ f₃ h₃ s₀ hs₀ s₃ j
  have both : (m₂ ≫ m₁) ≫ s₀.π j = s₂.π j ≫ map k n (a₂ j) ≫ map k n (a₁ j) := by
    rw [Category.assoc, fst₁, ← Category.assoc, fst₂, Category.assoc]
  constructor
  · rw [← fst₃, ← Category.assoc, homLeft, both]
  · rw [← both, ← Category.assoc, invLeft, fst₃]

end CategoryTheory.higherInfinitesimalsTuple
