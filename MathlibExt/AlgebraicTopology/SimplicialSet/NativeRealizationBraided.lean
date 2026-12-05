/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeRealizationMonoidal

/-!
# Braiding of the original native realization comparison

Both routes swap the original two coefficient simplices on the identity-weight coend
generators. The diagonal co-Yoneda isomorphism makes this a test of the entire map.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w

open CategoryTheory Limits Opposite MonoidalCategory BraidedCategory

namespace SSet.RealizationDiagonalGenerators

/-- The original forward coend comparison intertwines the original pointwise braidings. -/
theorem comparison_braiding (X Y : SimplicialObject SSet.{w}) :
    comparison X Y ≫ (β_ (realization.obj X) (realization.obj Y)).hom =
      realization.map (β_ X Y).hom ≫ comparison Y X := by
  apply (cancel_epi (diagonalIso (X ⊗ Y)).inv).mp
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  change (β_ (realization.obj X) (realization.obj Y)).hom.app m
      ((comparison X Y).app m (generator (X ⊗ Y) (𝟙 m.unop) ⟨x, y⟩)) =
    (comparison Y X).app m
      ((realization.map (β_ X Y).hom).app m (generator (X ⊗ Y) (𝟙 m.unop) ⟨x, y⟩))
  rw [comparison_identity_generator, realization_map_identity_generator]
  change (generator Y (𝟙 m.unop) y, generator X (𝟙 m.unop) x) =
    (comparison Y X).app m (generator (Y ⊗ X) (𝟙 m.unop) ⟨y, x⟩)
  rw [comparison_identity_generator]

end SSet.RealizationDiagonalGenerators
