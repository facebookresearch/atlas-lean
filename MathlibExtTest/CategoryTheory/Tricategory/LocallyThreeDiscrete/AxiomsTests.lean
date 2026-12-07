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

public import MathlibExt.CategoryTheory.Tricategory.LocallyThreeDiscrete.Axioms

/-!
# Locally three-discrete tricategory and thinness tests

Generic clients recover the full tricategory, its three axioms, and the local discreteness facts
used by later triequivalence obstructions.
-/

namespace CategoryTheory.LocallyThreeDiscrete.AxiomsTests

@[expose] public section

universe w v u

variable (B : Type u) [Bicategory.{w, v} B]

/-- The actual canonical elevation value, not an assumed instance. -/
@[instance_reducible]
def actualElevation : Tricategory.{w, w, v, u} (LocallyThreeDiscrete B) :=
  LocallyThreeDiscrete.tricategory

example : Tricategory.{w, w, v, u} (LocallyThreeDiscrete B) :=
  inferInstance

example {A₀ A₁ A₂ A₃ A₄ A₅ : LocallyThreeDiscrete B}
    (f₀ : A₀ ⟶ A₁) (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃)
    (f₃ : A₃ ⟶ A₄) (f₄ : A₄ ⟶ A₅) :
    TricategoryCells.k5Left f₀ f₁ f₂ f₃ f₄ =
      TricategoryCells.k5Right f₀ f₁ f₂ f₃ f₄ :=
  Tricategory.k5 f₀ f₁ f₂ f₃ f₄

example {A₀ A₁ A₂ A₃ : LocallyThreeDiscrete B}
    (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    TricategoryCells.unit₂Left f g h = TricategoryCells.unit₂Right f g h :=
  Tricategory.unit_left f g h

example {A₀ A₁ A₂ A₃ : LocallyThreeDiscrete B}
    (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    TricategoryCells.unit₃Left f g h = TricategoryCells.unit₃Right f g h :=
  Tricategory.unit_right f g h

example (a b : LocallyThreeDiscrete B) : Bicategory.IsLocallyDiscrete (a ⟶ b) :=
  LocallyThreeDiscrete.hom_isLocallyDiscrete a b

example {a b : LocallyThreeDiscrete B} (f g : a ⟶ b) : IsDiscrete (f ⟶ g) :=
  LocallyThreeDiscrete.twoCellHom_isDiscrete f g

example {a b : LocallyThreeDiscrete B} {f g : a ⟶ b} (η θ : f ⟶ g) :
    Subsingleton (η ⟶ θ) :=
  LocallyThreeDiscrete.threeCell_subsingleton η θ

example {a b : LocallyThreeDiscrete B} {f g : a ⟶ b}
    {η θ : f ⟶ g} (Γ Δ : η ⟶ θ) : Γ = Δ :=
  LocallyThreeDiscrete.threeCell_eq Γ Δ

end

end CategoryTheory.LocallyThreeDiscrete.AxiomsTests
