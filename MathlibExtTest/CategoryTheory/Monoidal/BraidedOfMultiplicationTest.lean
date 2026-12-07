/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Monoidal.Braided.OfMultiplication
import MathlibExt.CategoryTheory.Monoidal.NonsymmetricBraidedWitness

/-!
# Consumer test for `BraidedCategory.ofMultiplication`

Focused public-API checks for the generic two-law multiplication-to-braiding
constructor, specialized to the canonical tensor multiplication of the concrete
non-symmetric bicharacter witness so the braiding is observable via integer
labels.

Exercises elaboration with named `M`, `L`, `R`, `L_tensor`, `R_tensor`
arguments, local installation with ordinary `β_` notation, and the public
`ofMultiplication_braiding_hom` projection. No private helper is referenced.

Regression value: the single `β_` label check elaborates the two-law
constructor with named arguments, installs the returned `BraidedCategory`
locally, uses ordinary `β_` notation, and rewrites with the public six-factor
projection. A swapped `L`/`R`, broken `μ`, failed installation, or changed
braiding formula breaks elaboration, the rewrite, or the observable label.

No new public declaration, instance, notation, or proof machinery; anonymous
examples only. No symmetry or delooping claim here.
-/

namespace MathlibExtTest.BraidedOfMultiplicationTest

open CategoryTheory MonoidalCategory
open CategoryTheory.NonsymmetricBraidedWitness
open scoped CategoryTheory.Prod

noncomputable section

-- Single consumer covering elaboration, installation with `β_`, and the
-- public six-factor projection. Fails on constructor, installation,
-- orientation, or projection-formula regression.
example : True := by
  let L : Prod.sectR (𝟙_ Bichar) Bichar ⋙ MonoidalCategory.tensor Bichar ≅
      𝟭 Bichar :=
    NatIso.ofComponents (fun X => λ_ X) (fun {X Y} f => by
      simp only [Functor.comp_map, Prod.sectR_map, Functor.id_map]
      change ((𝟙 (𝟙_ Bichar) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f)
      have h : (𝟙 (𝟙_ Bichar) ⊗ₘ f) = (𝟙_ Bichar ◁ f) := by
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.id_whiskerRight,
          Category.id_comp]
      rw [h]
      exact MonoidalCategory.leftUnitor_naturality f)
  let R : Prod.sectL Bichar (𝟙_ Bichar) ⋙ MonoidalCategory.tensor Bichar ≅
      𝟭 Bichar :=
    NatIso.ofComponents (fun X => ρ_ X) (fun {X Y} f => by
      simp only [Functor.comp_map, Prod.sectL_map, Functor.id_map]
      change ((f ⊗ₘ 𝟙 (𝟙_ Bichar)) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f)
      have h : (f ⊗ₘ 𝟙 (𝟙_ Bichar)) = (f ▷ 𝟙_ Bichar) := by
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id,
          Category.comp_id]
      rw [h]
      exact MonoidalCategory.rightUnitor_naturality f)
  have hLiso : ∀ Z : Bichar, L.app Z = λ_ Z := fun Z => rfl
  have hRiso : ∀ Z : Bichar, R.app Z = ρ_ Z := fun Z => rfl
  let _ : (MonoidalCategory.tensor Bichar).Monoidal := inferInstance
  have hL_tensor : ∀ X Y : Bichar,
      Functor.LaxMonoidal.μ (MonoidalCategory.tensor Bichar)
        (𝟙_ Bichar, X) (𝟙_ Bichar, Y) ≫
        (MonoidalCategory.tensor Bichar).map
          ((λ_ (𝟙_ Bichar)).hom ×ₘ 𝟙 (X ⊗ Y)) ≫
        (L.app (X ⊗ Y)).hom =
        (L.app X).hom ⊗ₘ (L.app Y).hom := by
    intro X Y
    have hμ : Functor.LaxMonoidal.μ (MonoidalCategory.tensor Bichar)
        (𝟙_ Bichar, X) (𝟙_ Bichar, Y) =
        MonoidalCategory.tensorμ (𝟙_ Bichar) X (𝟙_ Bichar) Y := by
      simp only [MonoidalCategory.tensor_μ]
    have hmap : (MonoidalCategory.tensor Bichar).map
        ((λ_ (𝟙_ Bichar)).hom ×ₘ 𝟙 (X ⊗ Y)) =
        ((λ_ (𝟙_ Bichar)).hom ▷ (X ⊗ Y)) := by
      change (((λ_ (𝟙_ Bichar)).hom ⊗ₘ 𝟙 (X ⊗ Y)) =
        ((λ_ (𝟙_ Bichar)).hom ▷ (X ⊗ Y)))
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id,
        Category.comp_id]
    have hLapp : ∀ Z : Bichar, (L.app Z).hom = (λ_ Z).hom := fun Z => rfl
    rw [hμ, hmap, hLapp, hLapp, hLapp]
    exact (MonoidalCategory.leftUnitor_monoidal X Y).symm
  have hR_tensor : ∀ X Y : Bichar,
      Functor.LaxMonoidal.μ (MonoidalCategory.tensor Bichar)
        (X, 𝟙_ Bichar) (Y, 𝟙_ Bichar) ≫
        (MonoidalCategory.tensor Bichar).map
          (𝟙 (X ⊗ Y) ×ₘ (ρ_ (𝟙_ Bichar)).hom) ≫
        (R.app (X ⊗ Y)).hom =
        (R.app X).hom ⊗ₘ (R.app Y).hom := by
    intro X Y
    have hμ : Functor.LaxMonoidal.μ (MonoidalCategory.tensor Bichar)
        (X, 𝟙_ Bichar) (Y, 𝟙_ Bichar) =
        MonoidalCategory.tensorμ X (𝟙_ Bichar) Y (𝟙_ Bichar) := by
      simp only [MonoidalCategory.tensor_μ]
    have hmap : (MonoidalCategory.tensor Bichar).map
        (𝟙 (X ⊗ Y) ×ₘ (ρ_ (𝟙_ Bichar)).hom) =
        ((X ⊗ Y) ◁ (ρ_ (𝟙_ Bichar)).hom) := by
      change ((𝟙 (X ⊗ Y) ⊗ₘ (ρ_ (𝟙_ Bichar)).hom) =
        ((X ⊗ Y) ◁ (ρ_ (𝟙_ Bichar)).hom))
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.id_whiskerRight,
        Category.id_comp]
    have hRapp : ∀ Z : Bichar, (R.app Z).hom = (ρ_ Z).hom := fun Z => rfl
    rw [hμ, hmap, hRapp, hRapp, hRapp]
    have hunit : (ρ_ (𝟙_ Bichar)).hom = (λ_ (𝟙_ Bichar)).hom := by
      apply Prod.ext <;> rfl
    rw [hunit]
    exact (MonoidalCategory.rightUnitor_monoidal X Y).symm
  let _ : BraidedCategory Bichar :=
    BraidedCategory.ofMultiplication
      (M := MonoidalCategory.tensor Bichar) (L := L) (R := R)
      (L_tensor := hL_tensor) (R_tensor := hR_tensor)
  have hproj : (β_ (Bichar.mk 1) (Bichar.mk 2)).hom = _ :=
    BraidedCategory.ofMultiplication_braiding_hom
      (M := MonoidalCategory.tensor Bichar) (L := L) (R := R)
      (L_tensor := hL_tensor) (R_tensor := hR_tensor)
      (Bichar.mk 1) (Bichar.mk 2)
  have hβ : label (β_ (Bichar.mk 1) (Bichar.mk 2)).hom = 2 := by
    rw [hproj, hLiso, hRiso]
    decide
  exact True.intro

end

end MathlibExtTest.BraidedOfMultiplicationTest
