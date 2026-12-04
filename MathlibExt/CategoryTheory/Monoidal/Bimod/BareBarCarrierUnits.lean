/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Bimod.BareBarCarrierGrouping
public import MathlibExt.CategoryTheory.Monad.BarUnitWhiskering

/-!
# The original bimodule-bar unit at degree zero

The first actual degeneracy is the original free-right adjunction unit.
The complete carrier grouping sends it to the original tensor-monad unit
at the last coefficient. The proof keeps both original unitors and uses
the already constructed tensor-unit insertion square.

No unit cofibrancy, bar cofibrancy or weak-equivalence hypothesis occurs.
The higher-position degeneracy squares remain a separate proof obligation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace Bimod.BareBarCarrierUnits

open CategoryTheory MonoidalCategory Opposite MonObj
open BareBarCarrierGrouping
open scoped Simplicial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The original degree-zero degeneracy retains the actual algebra unit
and both complete original tensor-unit maps under reassociation. -/
theorem degree_zero_degeneracy (A B D : Mon C) (N : Bimod A B) (M : Bimod B D) :
    ((BareStrictBar.bar A B D N M).σ (0 : Fin 1)).hom ≫
        (degreeIso A B D N M 1).hom =
      (degreeIso A B D N M 0).hom ≫
        (N.X ◁ (Monad.tensorMonad B.X).η.app M.X) := by
  rw [BareStrictBar.bar_degeneracy]
  change ((BareBarModules.targetFunctor A B D M).map
    ((BareBarModules.monad A B).η.app (toLeftModule N))).hom ≫
      (degreeIso A B D N M 1).hom = _
  rw [BareBarModules.targetFunctor_map_hom, rightFreeMonad_unit_hom,
    degreeIso_one_hom, degreeIso_zero]
  change (((ρ_ N.X).inv ≫ N.X ◁ η[B.X]) ▷ M.X) ≫ (α_ N.X B.X M.X).hom =
    𝟙 (N.X ⊗ M.X) ≫ N.X ◁ (Monad.tensorMonad B.X).η.app M.X
  rw [Category.id_comp]
  exact Monad.tensorMonad_eta_whiskerRight B.X N.X M.X

end Bimod.BareBarCarrierUnits
