/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
**The native conjugate transformation satisfies the pointwise Hom-adjunction square.**

Let $F_1\dashv G_1$ and $F_2\dashv G_2$ be adjunctions between categories
$C,D$. A natural transformation $\alpha:F_2\to F_1$ has the native conjugate
$\beta:G_1\to G_2$. For $f:F_1(X)\to Y$, the $F_2\dashv G_2$ adjoint
of $f\circ\alpha_X$ is $\beta_Y\circ\widehat f$.

This equality is earned from the original units and naturality of the actual
native conjugate. No naturality square or comparison Iso is an assumption.
In preadditive categories, additivity of $F_2$ makes the native conjugation
an additive equivalence of the two transformation groups.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Adjunction

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ C}
  (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂)

/-- **Pointwise Hom naturality of the actual native conjugate.**

For $\alpha:F_2\to F_1$, $f:F_1(X)\to Y$ and
$\beta=\operatorname{conjugate}(\alpha):G_1\to G_2$, the adjoint of
$f\circ\alpha_X$ equals $\beta_Y\circ\widehat f$. The proof uses the
original unit-conjugacy equation and the naturality of $\beta$ at $f$.

Source: derived here.
-/
theorem homEquiv_conjugate (α : F₂ ⟶ F₁) {X : C} {Y : D} (f : F₁.obj X ⟶ Y) :
    adj₂.homEquiv X Y (α.app X ≫ f) =
      adj₁.homEquiv X Y f ≫ (conjugateEquiv adj₁ adj₂ α).app Y := by
  change adj₂.unit.app X ≫ G₂.map (α.app X ≫ f) =
    (adj₁.unit.app X ≫ G₁.map f) ≫ (conjugateEquiv adj₁ adj₂ α).app Y
  calc
    _ = (adj₂.unit.app X ≫ G₂.map (α.app X)) ≫ G₂.map f := by
      rw [Functor.map_comp, Category.assoc]
    _ = (adj₁.unit.app X ≫ (conjugateEquiv adj₁ adj₂ α).app (F₁.obj X)) ≫ G₂.map f := by
      rw [← unit_conjugateEquiv adj₁ adj₂ α X]
    _ = adj₁.unit.app X ≫
        ((conjugateEquiv adj₁ adj₂ α).app (F₁.obj X) ≫ G₂.map f) := Category.assoc _ _ _
    _ = adj₁.unit.app X ≫
        (G₁.map f ≫ (conjugateEquiv adj₁ adj₂ α).app Y) := by
      rw [← (conjugateEquiv adj₁ adj₂ α).naturality f]
    _ = _ := (Category.assoc _ _ _).symm

/-- **Inverse pointwise Hom naturality of the native conjugate.**

For $g:X\to G_1(Y)$ and native conjugate $\beta:G_1\to G_2$, the
inverse $F_2\dashv G_2$ adjoint of $\beta_Y\circ g$ is the inverse
$F_1\dashv G_1$ adjoint of $g$ precomposed with $\alpha_X$.

Source: derived here.
-/
theorem homEquiv_conjugate_symm (α : F₂ ⟶ F₁) {X : C} {Y : D} (g : X ⟶ G₁.obj Y) :
    (adj₂.homEquiv X Y).symm (g ≫ (conjugateEquiv adj₁ adj₂ α).app Y) =
      α.app X ≫ (adj₁.homEquiv X Y).symm g := by
  apply (adj₂.homEquiv X Y).injective
  rw [Equiv.apply_symm_apply, homEquiv_conjugate, Equiv.apply_symm_apply]

section Additive

variable [Preadditive C] [Preadditive D] [F₂.Additive]

/-- **Additivity of the native conjugate transformation.**

For $\alpha,\gamma:F_2\to F_1$ in preadditive categories, the conjugate
of $\alpha+\gamma$ is the sum of their native conjugates. Additivity of
$G_2$ is derived from $F_2\dashv G_2$ and additivity of $F_2$.

Source: derived here.
-/
theorem conjugateEquiv_add (α γ : F₂ ⟶ F₁) :
    conjugateEquiv adj₁ adj₂ (α + γ) =
      conjugateEquiv adj₁ adj₂ α + conjugateEquiv adj₁ adj₂ γ := by
  letI : G₂.Additive := adj₂.right_adjoint_additive
  apply NatTrans.ext
  funext Y
  simp only [conjugateEquiv_apply_app, NatTrans.add_app, Functor.map_add,
    Preadditive.comp_add, Preadditive.add_comp]

/-- **Additive equivalence of native conjugate transformation groups.**

For the two original adjunctions, native conjugation gives an additive
bijection $(F_2\to F_1)\simeq_+(G_1\to G_2)$. Its underlying
equivalence is the existing native mate construction.

Source: derived here.
-/
def conjugateAddEquiv : (F₂ ⟶ F₁) ≃+ (G₁ ⟶ G₂) :=
  { conjugateEquiv adj₁ adj₂ with map_add' := conjugateEquiv_add adj₁ adj₂ }

/-- **Original mate coordinate of the additive conjugation.**

For $\alpha:F_2\to F_1$, the additive conjugation is exactly its native
conjugate transformation, without a replacement formula or chosen square.

Source: derived here.
-/
theorem conjugateAddEquiv_apply (α : F₂ ⟶ F₁) :
    conjugateAddEquiv adj₁ adj₂ α = conjugateEquiv adj₁ adj₂ α := rfl

/-- **Original inverse mate coordinate of the additive conjugation.**

For $\beta:G_1\to G_2$, the inverse additive conjugation is the original
inverse native conjugation on transformations.

Source: derived here.
-/
theorem conjugateAddEquiv_symm_apply (β : G₁ ⟶ G₂) :
    (conjugateAddEquiv adj₁ adj₂).symm β = (conjugateEquiv adj₁ adj₂).symm β := rfl

end Additive

end CategoryTheory.Adjunction
