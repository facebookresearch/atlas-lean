/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The actual constant tensor-unit functor

The constant functor with value the native tensor unit has canonical
strong monoidal comparisons. Native monoidal coherence proves all
comparison laws, and native braiding-unit coherence proves braided
compatibility. This functor supplies the actual target for monoidal
augmentation natural transformations.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe uC vC uD vD

namespace CategoryTheory.Functor

variable (C : Type uC) [Category.{vC} C] [MonoidalCategory C]
  (D : Type uD) [Category.{vD} D] [MonoidalCategory D]

/-- The actual constant functor with value the native target tensor unit. -/
def constantUnit : C ⥤ D := (Functor.const C).obj (𝟙_ D)

/-- Native unit and tensor-unit comparisons give the canonical monoidal core. -/
def constantUnitCore : (constantUnit C D).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := λ_ (𝟙_ D)
  associativity _ _ _ := by
    change ((λ_ (𝟙_ D)).hom ▷ (𝟙_ D)) ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 _ =
      (α_ (𝟙_ D) (𝟙_ D) (𝟙_ D)).hom ≫
        (𝟙_ D) ◁ (λ_ (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom
    monoidal_coherence
  left_unitality _ := by
    change (λ_ (𝟙_ D)).hom = (𝟙 (𝟙_ D) ▷ (𝟙_ D)) ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 _
    monoidal_coherence
  right_unitality _ := by
    change (ρ_ (𝟙_ D)).hom = (𝟙_ D) ◁ (𝟙 (𝟙_ D)) ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 _
    monoidal_coherence

/-- The actual constant-unit functor is strong monoidal. -/
instance constantUnit_monoidal : (constantUnit C D).Monoidal :=
  (constantUnitCore C D).toMonoidal

@[simp] theorem constantUnit_ε :
    Functor.LaxMonoidal.ε (constantUnit C D) = 𝟙 (𝟙_ D) := rfl

@[simp] theorem constantUnit_μ (X Y : C) :
    Functor.LaxMonoidal.μ (constantUnit C D) X Y = (λ_ (𝟙_ D)).hom := rfl

variable [BraidedCategory C] [BraidedCategory D]

/-- Native braiding-unit coherence proves the actual constant-unit functor is lax braided. -/
instance constantUnit_laxBraided : (constantUnit C D).LaxBraided where
  toLaxMonoidal := constantUnit_monoidal C D |>.toLaxMonoidal
  braided _ _ := by
    change (λ_ (𝟙_ D)).hom ≫ 𝟙 _ =
      (β_ (𝟙_ D) (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom
    rw [Category.comp_id, braiding_leftUnitor]
    monoidal_coherence

end CategoryTheory.Functor
