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

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical

/-!
# Separate and simultaneous cubical naturality

Naturality in the two individual variables is equivalent to the full
source simultaneous naturality law. The reconstruction uses the actual
whiskering exchange in the arbitrary target bicategory.

## References

* Nick Gurski, *An algebraic theory of tricategories*, manuscript of 9 March
  2007, Proposition 5.2.2, printed pp.62–64.
-/

@[expose] public section

namespace CategoryTheory.Gray

open Bicategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
variable {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
variable {C : Type u₃} [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]

/-- `γ_naturality` at `α = 𝟙`: naturality of `γ` in the second variable alone. -/
def GammaNatBeta {obj : A → B → C} (F : CubicalData A B C obj) : Prop :=
  ∀ {a a' : A} (f : a ⟶ a') {b b' : B} {g g' : b ⟶ b'} (β : g ⟶ g'),
    ((F.right a).map₂ β ▷ (F.left b').map f) ≫ (F.γ f g').hom =
      (F.γ f g).hom ≫ ((F.left b).map f ◁ (F.right a').map₂ β)

/-- `γ_naturality` at `β = 𝟙`: naturality of `γ` in the first variable alone. -/
def GammaNatAlpha {obj : A → B → C} (F : CubicalData A B C obj) : Prop :=
  ∀ {a a' : A} {f f' : a ⟶ a'} (α : f ⟶ f') {b b' : B} (g : b ⟶ b'),
    ((F.right a).map g ◁ (F.left b').map₂ α) ≫ (F.γ f' g).hom =
      (F.γ f g).hom ≫ ((F.left b).map₂ α ▷ (F.right a').map g)

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- **The two special cases imply the full axiom.**

Writing `P = F.right a`, `Q = F.right a'`, `u_b = (F.left b).map f`, `v_b = (F.left b).map f'` and
`m_b = (F.left b).map₂ α`, the calculation is

```
  (P.map₂ β ▷ u_{b'}) ≫ (P.map g' ◁ m_{b'}) ≫ γ_{f',g'}
= (P.map₂ β ▷ u_{b'}) ≫ γ_{f,g'} ≫ (m_b ▷ Q.map g')      -- hα at g'
= γ_{f,g} ≫ (u_b ◁ Q.map₂ β) ≫ (m_b ▷ Q.map g')          -- hβ at f
= γ_{f,g} ≫ (m_b ▷ Q.map g) ≫ (v_b ◁ Q.map₂ β)           -- whisker_exchange
```
-/
theorem gamma_naturality_of_split {obj : A → B → C} (F : CubicalData A B C obj)
    (hβ : GammaNatBeta F) (hα : GammaNatAlpha F)
    {a a' : A} {f f' : a ⟶ a'} (α : f ⟶ f') {b b' : B} {g g' : b ⟶ b'} (β : g ⟶ g') :
    ((F.right a).map₂ β ▷ (F.left b').map f) ≫
        ((F.right a).map g' ◁ (F.left b').map₂ α) ≫ (F.γ f' g').hom =
      (F.γ f g).hom ≫ ((F.left b).map₂ α ▷ (F.right a').map g) ≫
        ((F.left b).map f' ◁ (F.right a').map₂ β) := by
  rw [hα α g', ← Category.assoc, hβ f β, Category.assoc, Bicategory.whisker_exchange]

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- The full axiom implies its `α = 𝟙` special case. -/
theorem gammaNatBeta_of {obj : A → B → C} (F : CubicalData A B C obj)
    (h : ∀ {a a' : A} {f f' : a ⟶ a'} (α : f ⟶ f') {b b' : B} {g g' : b ⟶ b'} (β : g ⟶ g'),
      ((F.right a).map₂ β ▷ (F.left b').map f) ≫
          ((F.right a).map g' ◁ (F.left b').map₂ α) ≫ (F.γ f' g').hom =
        (F.γ f g).hom ≫ ((F.left b).map₂ α ▷ (F.right a').map g) ≫
          ((F.left b).map f' ◁ (F.right a').map₂ β)) :
    GammaNatBeta F := by
  intro a a' f b b' g g' β
  have := h (𝟙 f) β
  simpa using this

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- The full axiom implies its `β = 𝟙` special case. -/
theorem gammaNatAlpha_of {obj : A → B → C} (F : CubicalData A B C obj)
    (h : ∀ {a a' : A} {f f' : a ⟶ a'} (α : f ⟶ f') {b b' : B} {g g' : b ⟶ b'} (β : g ⟶ g'),
      ((F.right a).map₂ β ▷ (F.left b').map f) ≫
          ((F.right a).map g' ◁ (F.left b').map₂ α) ≫ (F.γ f' g').hom =
        (F.γ f g).hom ≫ ((F.left b).map₂ α ▷ (F.right a').map g) ≫
          ((F.left b).map f' ◁ (F.right a').map₂ β)) :
    GammaNatAlpha F := by
  intro a a' f f' α b b' g
  have := h α (𝟙 g)
  simpa using this

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- The split form is *equivalent* to `γ_naturality`. -/
theorem gammaNat_iff_split {obj : A → B → C} (F : CubicalData A B C obj) :
    (∀ {a a' : A} {f f' : a ⟶ a'} (α : f ⟶ f') {b b' : B} {g g' : b ⟶ b'} (β : g ⟶ g'),
        ((F.right a).map₂ β ▷ (F.left b').map f) ≫
            ((F.right a).map g' ◁ (F.left b').map₂ α) ≫ (F.γ f' g').hom =
          (F.γ f g).hom ≫ ((F.left b).map₂ α ▷ (F.right a').map g) ≫
            ((F.left b).map f' ◁ (F.right a').map₂ β)) ↔
      GammaNatBeta F ∧ GammaNatAlpha F :=
  ⟨fun h => ⟨gammaNatBeta_of F h, gammaNatAlpha_of F h⟩,
    fun h _ _ _ _ α _ _ _ _ β => gamma_naturality_of_split F h.1 h.2 α β⟩

omit [Bicategory.Strict A] [Bicategory.Strict B] in
/-- The `IsCubical` field, recovered from the split form. -/
theorem IsCubical.γ_naturality_of_split {obj : A → B → C} {F : CubicalData A B C obj}
    (hF : IsCubical F) : GammaNatBeta F ∧ GammaNatAlpha F :=
  (gammaNat_iff_split F).1 (by
    intro _ _ _ _ α _ _ _ _ hb
    exact hF.γ_naturality α hb)

end CategoryTheory.Gray
