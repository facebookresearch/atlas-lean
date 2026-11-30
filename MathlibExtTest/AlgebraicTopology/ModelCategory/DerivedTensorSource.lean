/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceCoherence

/-!
# Generic derived tensor API probes

These examples retain independent category universes and use only the literal
tensor source criteria. They require neither symmetry, closedness nor
cofibrancy of the ordinary tensor unit, and retain the complete original Q
projection and map formulas.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory MonoidalCategory HomotopicalAlgebra
open HomotopicalAlgebra.DerivedTensorSource

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [TensorCriteria C]

local notation "γ" => MorphismProperty.Q (weakEquivalences C)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)

example (d : GeneratedFunctorialReplacements.Data (C := C)) : MonoidalCategory Ho :=
  MonoidalHo.monoidalCategory d

example (d : GeneratedFunctorialReplacements.Data (C := C)) (X Y : C)
    [IsCofibrant X] [IsCofibrant Y] :
    ((tensor d).obj ((γ).obj X)).obj ((γ).obj Y) ≅ (γ).obj (X ⊗ Y) :=
  cofibrantComparison d X Y

example (d : GeneratedFunctorialReplacements.Data (C := C))
    {X Y : C} (f : X ⟶ Y) (K : C) :
    ((tensor d).map ((γ).map f)).app ((γ).obj K) ≫ (comparison d Y K).hom =
      (comparison d X K).hom ≫ (γ).map (d.Q.map f ▷ d.Q.obj K) :=
  comparison_naturality_left d f K
