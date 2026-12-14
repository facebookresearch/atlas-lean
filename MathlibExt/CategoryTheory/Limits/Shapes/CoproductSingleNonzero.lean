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

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Coproducts with one possibly nonzero component

The actual coproduct is identified with its retained component. Every other
component is zero; the inverse is the original coprojection and the forward
map uses the original coproduct universal property.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {I : Type w} (F : I → C) [HasCoproduct F]

/-- A coproduct with all but one component zero is canonically its
retained component, with the original coprojection as inverse. -/
def coproductIsoOfSingleNonzero (i₀ : I) (hF : ∀ i, i ≠ i₀ → IsZero (F i)) :
    ∐ F ≅ F i₀ := by
  classical
  let p : ∐ F ⟶ F i₀ := Sigma.desc (fun i =>
    if hi : i = i₀ then eqToHom (congrArg F hi) else 0)
  refine
    { hom := p
      inv := Sigma.ι F i₀
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply Sigma.hom_ext
    intro i
    by_cases hi : i = i₀
    · subst i
      simp only [p, Category.assoc, Sigma.ι_desc, Sigma.ι_comp_desc_assoc, dif_pos rfl,
        eqToHom_refl, Category.id_comp, Category.comp_id]
    · exact (hF i hi).eq_of_src _ _
  · simp only [p, Sigma.ι_desc, dif_pos rfl, eqToHom_refl]

/-- The original retained coprojection is exactly the inverse comparison. -/
@[simp]
theorem coproductIsoOfSingleNonzero_inv (i₀ : I)
    (hF : ∀ i, i ≠ i₀ → IsZero (F i)) :
    (coproductIsoOfSingleNonzero F i₀ hF).inv = Sigma.ι F i₀ := rfl

/-- The comparison followed by the retained coprojection is the identity
of the actual original coproduct. -/
@[reassoc (attr := simp)]
theorem coproductIsoOfSingleNonzero_hom_ι (i₀ : I)
    (hF : ∀ i, i ≠ i₀ → IsZero (F i)) :
    (coproductIsoOfSingleNonzero F i₀ hF).hom ≫ Sigma.ι F i₀ = 𝟙 (∐ F) :=
  (coproductIsoOfSingleNonzero F i₀ hF).hom_inv_id

end CategoryTheory.Limits
