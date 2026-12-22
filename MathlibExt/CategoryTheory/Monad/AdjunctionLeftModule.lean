/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.CategoryTheory.Monad.Module
public import Mathlib.CategoryTheory.Monad.Adjunction

/-! Original left monadic modules of an adjunction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe vC vD uC uD
open CategoryTheory
namespace CategoryTheory.Monad
variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {F : C ⥤ D} {U : D ⥤ C}

/-- Canonical left `adj.toMonad`-module carried by the right adjoint: the
action at `Y` is `U.map` of the counit at `Y`. The unit law is the right
triangle identity; naturality and associativity follow from naturality of the
counit after splitting `U.map` over composition. -/
def adjLeftModule (adj : F ⊣ U) : LeftModule D adj.toMonad :=
  LeftModule.mk U
    { app := fun Y => U.map (adj.counit.app Y)
      naturality := fun Y₁ Y₂ g => by
        have h := congrArg (U.map) (adj.counit.naturality g)
        simp only [Functor.map_comp, Functor.id_map] at h
        exact h }
    (fun Y => adj.right_triangle_components Y)
    (fun Y => by
      have h :=
        congrArg (U.map) (adj.counit.naturality (adj.counit.app Y))
      simp only [Functor.map_comp, Functor.id_map] at h
      exact h.symm)

/-- The underlying functor of the left module is the right adjoint. -/
@[simp]
theorem adjLeftModule_functor (adj : F ⊣ U) :
    (adjLeftModule adj).functor = U :=
  rfl

/-- The left-module action is `U.map` of the counit. -/
@[simp]
theorem adjLeftModule_action_app (adj : F ⊣ U) (Y : D) :
    (adjLeftModule adj).action.app Y = U.map (adj.counit.app Y) :=
  rfl


end CategoryTheory.Monad
