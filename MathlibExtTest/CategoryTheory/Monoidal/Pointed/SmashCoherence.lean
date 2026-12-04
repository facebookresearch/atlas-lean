/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Pointed.Smash

open CategoryTheory Limits MonoidalCategory Pointed

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C]
  [CartesianMonoidalCategory C] [SymmetricCategory C]
  [MonoidalClosed C] [HasFiniteColimits C] (P : C) (hP : IsTerminal P)

-- The constructed smash factory satisfies the entire four-object pentagon.
example (W X Y Z : Under P) :
    letI : MonoidalCategory (Under P) := smashMonoidalCategory P hP
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  let : MonoidalCategory (Under P) := smashMonoidalCategory P hP
  exact MonoidalCategory.pentagon W X Y Z

-- Both original unitors and the associator satisfy the complete smash triangle.
example (X Y : Under P) :
    letI : MonoidalCategory (Under P) := smashMonoidalCategory P hP
    (α_ X (𝟙_ (Under P)) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y := by
  let : MonoidalCategory (Under P) := smashMonoidalCategory P hP
  exact MonoidalCategory.triangle X Y

-- The actual smash braiding, rather than an input symmetry dictionary, is involutive.
example (X Y : Under P) :
    letI : MonoidalCategory (Under P) := smashMonoidalCategory P hP
    letI : SymmetricCategory (Under P) := smashSymmetricCategory P hP
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  let : MonoidalCategory (Under P) := smashMonoidalCategory P hP
  let : SymmetricCategory (Under P) := smashSymmetricCategory P hP
  exact SymmetricCategory.symmetry X Y

-- The same tensor morphism preserves the original quotient map in both variables.
example {X X' Y Y' : Under P} (f : X ⟶ X') (g : Y ⟶ Y') :
    (smashPresentation P hP X Y).2.1.inl ≫
        (@MonoidalCategory.tensorHom (Under P) _
          (smashMonoidalCategory P hP).toMonoidalCategoryStruct
          X X' Y Y' f g).right =
      (f.right ⊗ₘ g.right) ≫ (smashPresentation P hP X' Y').2.1.inl :=
  smashQuotient_naturality P hP f g
