/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# The two full horizontal source recipes at the actual product cells

Both recipes include their original source equality bookends. Ordinary
unitor naturality identifies them with the supplied pair of arbitrary
2-cells, with no invertibility assumption on either cell.
-/

@[expose] public section

namespace CategoryTheory.Gray

open Category Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂

section UnitSquares
variable {D : Type u₁} [Bicategory.{w₁, v₁} D] [Bicategory.Strict D]

/-- The full identity-left source square retains its original unitor bookends. -/
theorem leftUnit_source_square {a b : D} {f g : a ⟶ b} (eta : f ⟶ g) :
    eqToHom (Category.id_comp f).symm ≫ (𝟙 a ◁ eta) ≫
      eqToHom (Category.id_comp g) = eta := by
  have h : (λ_ f).inv ≫ (𝟙 a ◁ eta) ≫ (λ_ g).hom = eta := by
    rw [Bicategory.leftUnitor_naturality]
    simp
  simpa only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv] using h

/-- The full identity-right source square retains both original unitor bookends. -/
theorem rightUnit_source_square {a b : D} {f g : a ⟶ b} (eta : f ⟶ g) :
    eqToHom (Category.comp_id f).symm ≫ (eta ▷ 𝟙 b) ≫
      eqToHom (Category.comp_id g) = eta := by
  have h : (ρ_ f).inv ≫ (eta ▷ 𝟙 b) ≫ (ρ_ g).hom = eta := by
    rw [Bicategory.rightUnitor_naturality]
    simp
  simpa only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv] using h

end UnitSquares

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]

/-- The two second-first source factors have the specified complete composite. -/
theorem bThenA_source_eq {a a' : A} (f : a ⟶ a') {b b' : B} (g : b ⟶ b') :
    (((𝟙 a, g) : (a, b) ⟶ (a, b')) ≫
      ((f, 𝟙 b') : (a, b') ⟶ (a', b')) : (a, b) ⟶ (a', b')) = (f, g) := by
  apply Prod.ext <;> simp

/-- The first-second source factors have the same prescribed complete composite. -/
theorem aThenB_source_eq {a a' : A} (f : a ⟶ a') {b b' : B} (g : b ⟶ b') :
    (((f, 𝟙 b) : (a, b) ⟶ (a', b)) ≫
      ((𝟙 a', g) : (a', b) ⟶ (a', b')) : (a, b) ⟶ (a', b')) = (f, g) := by
  apply Prod.ext <;> simp

/-- The second-first horizontal source recipe is the original supplied pair of 2-cells. -/
theorem bThenA_source_naturality {a a' : A} {f f' : a ⟶ a'} (alpha : f ⟶ f')
    {b b' : B} {g g' : b ⟶ b'} (beta : g ⟶ g') :
    let u : (a, b) ⟶ (a, b') := (𝟙 a, g)
    let u' : (a, b) ⟶ (a, b') := (𝟙 a, g')
    let v : (a, b') ⟶ (a', b') := (f, 𝟙 b')
    let v' : (a, b') ⟶ (a', b') := (f', 𝟙 b')
    let alphaU : u ⟶ u' := (𝟙 (𝟙 a), beta)
    let alphaV : v ⟶ v' := (alpha, 𝟙 (𝟙 b'))
    eqToHom (bThenA_source_eq f g).symm ≫
        ((alphaU ▷ v) ≫ (u' ◁ alphaV)) ≫ eqToHom (bThenA_source_eq f' g') =
      ((alpha, beta) : ((f, g) : (a, b) ⟶ (a', b')) ⟶ (f', g')) := by
  dsimp only
  apply Prod.ext
  · simpa [Category.assoc] using leftUnit_source_square alpha
  · simpa [Category.assoc] using rightUnit_source_square beta

/-- The first-second horizontal source recipe has exactly the same full pair value. -/
theorem aThenB_source_naturality {a a' : A} {f f' : a ⟶ a'} (alpha : f ⟶ f')
    {b b' : B} {g g' : b ⟶ b'} (beta : g ⟶ g') :
    let u : (a, b) ⟶ (a', b) := (f, 𝟙 b)
    let u' : (a, b) ⟶ (a', b) := (f', 𝟙 b)
    let v : (a', b) ⟶ (a', b') := (𝟙 a', g)
    let v' : (a', b) ⟶ (a', b') := (𝟙 a', g')
    let alphaU : u ⟶ u' := (alpha, 𝟙 (𝟙 b))
    let alphaV : v ⟶ v' := (𝟙 (𝟙 a'), beta)
    eqToHom (aThenB_source_eq f g).symm ≫
        ((alphaU ▷ v) ≫ (u' ◁ alphaV)) ≫ eqToHom (aThenB_source_eq f' g') =
      ((alpha, beta) : ((f, g) : (a, b) ⟶ (a', b')) ⟶ (f', g')) := by
  dsimp only
  apply Prod.ext
  · simpa [Category.assoc] using rightUnit_source_square alpha
  · simpa [Category.assoc] using leftUnit_source_square beta

end CategoryTheory.Gray

#print axioms CategoryTheory.Gray.bThenA_source_naturality
#print axioms CategoryTheory.Gray.aThenB_source_naturality
