/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeRealizationDiagonalIso

/-!
# Associativity of the native binary realization comparison

The two iterates of the original diagonal comparison agree through the original associators.
The calculation on the identity-weight generators suffices by the co-Yoneda isomorphism.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w

open CategoryTheory Limits Opposite MonoidalCategory

namespace SSet.RealizationDiagonalGenerators

/-- On the identity-weight generator, realization of a diagram map is its original component. -/
theorem realization_map_identity_generator {X Y : SimplicialObject SSet.{w}} (f : X ⟶ Y)
    (m : SimplexCategory) (x : (X.obj (op m)).obj (op m)) :
    (realization.map f).app (op m) (generator X (𝟙 m) x) =
      generator Y (𝟙 m) ((f.app (op m)).app (op m) x) := by
  have h := TensorCoend.map_ι scalar.{w}.flip SSet.stdSimplex f m
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op m))
    ⟨stdSimplex.objEquiv.symm (𝟙 m), x⟩

/-- The two native binary comparisons agree on three varying diagrams after reassociating. -/
theorem comparison_associativity (X Y Z : SimplicialObject SSet.{w}) :
    comparison (X ⊗ Y) Z ≫ (comparison X Y ▷ realization.obj Z) ≫
        (α_ (realization.obj X) (realization.obj Y) (realization.obj Z)).hom =
      realization.map (α_ X Y Z).hom ≫ comparison X (Y ⊗ Z) ≫
        (realization.obj X ◁ comparison Y Z) := by
  apply (cancel_epi (diagonalIso ((X ⊗ Y) ⊗ Z)).inv).mp
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨x, y⟩, z⟩
  change
    (α_ (realization.obj X) (realization.obj Y) (realization.obj Z)).hom.app m
      ((comparison X Y ▷ realization.obj Z).app m
        ((comparison (X ⊗ Y) Z).app m
          (generator ((X ⊗ Y) ⊗ Z) (𝟙 m.unop) ⟨⟨x, y⟩, z⟩))) =
    (realization.obj X ◁ comparison Y Z).app m
      ((comparison X (Y ⊗ Z)).app m
        ((realization.map (α_ X Y Z).hom).app m
          (generator ((X ⊗ Y) ⊗ Z) (𝟙 m.unop) ⟨⟨x, y⟩, z⟩)))
  rw [comparison_identity_generator (X ⊗ Y) Z, realization_map_identity_generator]
  change
    (((comparison X Y).app m (generator (X ⊗ Y) (𝟙 m.unop) ⟨x, y⟩)).1,
      ((comparison X Y).app m (generator (X ⊗ Y) (𝟙 m.unop) ⟨x, y⟩)).2,
      generator Z (𝟙 m.unop) z) =
    (((comparison X (Y ⊗ Z)).app m
        (generator (X ⊗ (Y ⊗ Z)) (𝟙 m.unop) ⟨x, y, z⟩)).1,
      (comparison Y Z).app m ((comparison X (Y ⊗ Z)).app m
        (generator (X ⊗ (Y ⊗ Z)) (𝟙 m.unop) ⟨x, y, z⟩)).2)
  rw [comparison_identity_generator X Y, comparison_identity_generator X (Y ⊗ Z)]
  change (generator X (𝟙 m.unop) x, generator Y (𝟙 m.unop) y, generator Z (𝟙 m.unop) z) =
    (generator X (𝟙 m.unop) x,
      (comparison Y Z).app m (generator (Y ⊗ Z) (𝟙 m.unop) ⟨y, z⟩))
  rw [comparison_identity_generator Y Z]

/-- Naturality for the native comparison retains the original tensor of the two diagram maps. -/
theorem comparison_natural {X X' Y Y' : SimplicialObject SSet.{w}} (f : X ⟶ X') (g : Y ⟶ Y') :
    realization.map (f ⊗ₘ g) ≫ comparison X' Y' =
      comparison X Y ≫ (realization.map f ⊗ₘ realization.map g) :=
  HomotopicalAlgebra.RealizationTensorDiagonal.comparison_naturality (Iso.refl scalar.{w})
    (HomotopicalAlgebra.RealizationTensorDiagonal.cartesianWeightDiagonal (𝟭 SSet.{w})) f g

end SSet.RealizationDiagonalGenerators
