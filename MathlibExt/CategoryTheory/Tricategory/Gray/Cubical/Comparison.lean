/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.EqToHom

/-!
# The comparison of a cubical rectangle

This native pasting moves the given middle square through its two unchanged
outer edges. The specified axis composition equalities supply its initial
transport.
-/

@[expose] public section

namespace CategoryTheory.Gray.CubicalData

open Bicategory

universe w v u

variable {D : Type u} [Bicategory.{w, v} D]

/-- The full rectangle comparison with the given middle Iso and axis images. -/
def rectangleComparison {x₀ x₁ x₂ y₁ y₂ z₂ : D}
    (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) (d : x₂ ⟶ y₂)
    (e : x₁ ⟶ y₁) (t : y₁ ⟶ y₂) (v : y₂ ⟶ z₂)
    (ab : x₀ ⟶ x₂) (dv : x₂ ⟶ z₂)
    (hab : ab = a ≫ b) (hdv : dv = d ≫ v) (γ : b ≫ d ≅ e ≫ t) :
    ab ≫ dv ≅ (a ≫ e) ≫ (t ≫ v) :=
  eqToIso (congrArg₂ (fun j k => j ≫ k) hab hdv) ≪≫
    (α_ a b (d ≫ v) ≪≫ whiskerLeftIso a (α_ b d v).symm) ≪≫
    whiskerLeftIso a (whiskerRightIso γ v) ≪≫
    (whiskerLeftIso a (α_ e t v) ≪≫ (α_ a e (t ≫ v)).symm)

end CategoryTheory.Gray.CubicalData
