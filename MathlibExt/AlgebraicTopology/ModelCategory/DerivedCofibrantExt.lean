/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Codex
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Localization.HasLocalization

/-!
# Equality of natural transformations from cofibrant representatives

In a model category, each initial map factors through a cofibrant object
by a trivial fibration. Naturality along these individual weak maps extends
equality on cofibrant representatives to the whole localization. No
functorial replacement is required, including for several variables.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v uD vD

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D]

local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)
local notation "π" => MorphismProperty.Q (weakEquivalences C)

/-- Equality on cofibrant representatives determines a natural transformation
on the localization. -/
theorem natTrans_ext_cofibrant {F G : Ho ⥤ D} {τ τ' : F ⟶ G}
    (h : ∀ (X : C) [IsCofibrant X], τ.app ((π).obj X) = τ'.app ((π).obj X)) : τ = τ' := by
  apply Localization.natTrans_ext π (weakEquivalences C)
  intro X
  let a := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C)
    (initial.to X)
  let : Cofibration a.i := (cofibration_iff a.i).mpr a.hi
  let : IsCofibrant a.Z :=
    (isCofibrant_iff_of_isInitial a.i initialIsInitial).mpr inferInstance
  let : IsIso ((π).map a.p) :=
    Localization.inverts π (weakEquivalences C) a.p a.hp.2
  apply (cancel_epi (F.map ((π).map a.p))).mp
  rw [τ.naturality, τ'.naturality, h a.Z]

/-- Equality on pairs of cofibrant representatives determines a bifunctor transformation. -/
theorem natTrans₂_ext_cofibrant {F G : Ho ⥤ Ho ⥤ D} {τ τ' : F ⟶ G}
    (h : ∀ (X Y : C) [IsCofibrant X] [IsCofibrant Y],
      (τ.app ((π).obj X)).app ((π).obj Y) = (τ'.app ((π).obj X)).app ((π).obj Y)) : τ = τ' := by
  apply natTrans_ext_cofibrant
  intro X _
  apply natTrans_ext_cofibrant
  intro Y _
  exact h X Y

/-- Equality on triples of cofibrant representatives determines a trifunctor transformation. -/
theorem natTrans₃_ext_cofibrant {F G : Ho ⥤ Ho ⥤ Ho ⥤ D} {τ τ' : F ⟶ G}
    (h : ∀ (X Y Z : C) [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Z],
      ((τ.app ((π).obj X)).app ((π).obj Y)).app ((π).obj Z) =
        ((τ'.app ((π).obj X)).app ((π).obj Y)).app ((π).obj Z)) : τ = τ' := by
  apply natTrans_ext_cofibrant
  intro X _
  apply natTrans₂_ext_cofibrant
  intro Y Z _ _
  exact h X Y Z

/-- Equality on four cofibrant representatives determines a four-variable transformation. -/
theorem natTrans₄_ext_cofibrant {F G : Ho ⥤ Ho ⥤ Ho ⥤ Ho ⥤ D}
    {τ τ' : F ⟶ G}
    (h : ∀ (X Y Z E : C) [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Z] [IsCofibrant E],
      (((τ.app ((π).obj X)).app ((π).obj Y)).app ((π).obj Z)).app ((π).obj E) =
        (((τ'.app ((π).obj X)).app ((π).obj Y)).app ((π).obj Z)).app ((π).obj E)) : τ = τ' := by
  apply natTrans_ext_cofibrant
  intro X _
  apply natTrans₃_ext_cofibrant
  intro Y Z E _ _ _
  exact h X Y Z E

end HomotopicalAlgebra
