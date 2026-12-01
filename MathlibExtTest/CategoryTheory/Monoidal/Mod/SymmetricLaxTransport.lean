/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Mod.SymmetricLaxTransport

/-!
# Unit-scalar checks for lax module transport

A module over the tensor-unit monoid carries its canonical unit action.
Transport along the actual unique monoid map from the source unit, for an
arbitrary lax monoidal functor, recovers the canonical unit action on its
image. This exercises both the actual lax unit and tensorator.
-/

set_option autoImplicit false
noncomputable section
universe uC vC uD vD
open CategoryTheory MonoidalCategory

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
  (G : D ⥤ C) [G.LaxMonoidal]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
example (X : D) :
    ((SymmetricLaxModuleTransport.rightFunctor G
      (default : Mon.trivial C ⟶ (Functor.mapMon G).obj (Mon.trivial D))).obj
        (⟨X⟩ : Mod D (𝟙_ D))).mod.smul = (λ_ (G.obj X)).hom := by
  have hu : (default : Mon.trivial C ⟶ (Functor.mapMon G).obj (Mon.trivial D)).hom =
      Functor.LaxMonoidal.ε G := by
    change Functor.LaxMonoidal.ε G ≫ G.map (𝟙 (𝟙_ D)) = Functor.LaxMonoidal.ε G
    rw [G.map_id, Category.comp_id]
  rw [SymmetricLaxModuleTransport.rightFunctor_action, hu]
  exact (Functor.LaxMonoidal.left_unitality G X).symm

end
