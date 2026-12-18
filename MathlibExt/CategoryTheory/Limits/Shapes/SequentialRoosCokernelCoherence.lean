/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosCokernelComparison

/-!
# Identity, composition and inverse projections for the actual Roos coefficient map

The original mapped quotient projection is epic. Its characteristic therefore
proves the identity and composition laws for the canonical right-exact map.
When the specified original product is preserved, the earned inverse comparison
has the original inverse-product quotient formula.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD uE vE

namespace CategoryTheory.Limits.SequentialRoos

variable {C : Type u} [Category.{v} C] [Preadditive C]
    [HasCountableProducts C] [HasCokernels C]
    {D : Type uD} [Category.{vD} D] [Preadditive D]
    [HasCountableProducts D] [HasCokernels D]
    (H : C ⥤ D) [H.Additive] [PreservesFiniteColimits H]

/-- The original quotient characteristic uniquely determines the actual coefficient map. -/
theorem cokernelComparison_eq_of_π (A : ℕᵒᵖ ⥤ C)
    (f : H.obj (sequentialLimOne A) ⟶ sequentialLimOne (A ⋙ H))
    (hf : H.map (sequentialLimOneπ A) ≫ f =
      productComparison H A ≫ sequentialLimOneπ (A ⋙ H)) :
    f = cokernelComparison H A := by
  apply (cancel_epi (H.map (sequentialLimOneπ A))).1
  exact hf.trans (cokernelComparison_π H A).symm

/-- The identity coefficient functor gives the same original identity cokernel map. -/
theorem cokernelComparison_id (A : ℕᵒᵖ ⥤ C) :
    cokernelComparison (𝟭 C) A = 𝟙 (sequentialLimOne A) := by
  apply (cancel_epi (sequentialLimOneπ A)).1
  rw [Category.comp_id]
  have h := cokernelComparison_π (𝟭 C) A
  change sequentialLimOneπ A ≫ cokernelComparison (𝟭 C) A =
    productComparison (𝟭 C) A ≫ sequentialLimOneπ A at h
  have h' : sequentialLimOneπ A ≫ cokernelComparison (𝟭 C) A =
      𝟙 (sequentialProduct A) ≫ sequentialLimOneπ A := by
    simpa only [Functor.id_map, productComparison_id] using h
  exact h'.trans (Category.id_comp (sequentialLimOneπ A))

section Composition

variable {E : Type uE} [Category.{vE} E] [Preadditive E]
    [HasCountableProducts E] [HasCokernels E]
    (J : D ⥤ E) [J.Additive] [PreservesFiniteColimits J]

/-- Actual coefficient comparisons compose in the original right-exact order. -/
@[reassoc]
theorem cokernelComparison_comp (A : ℕᵒᵖ ⥤ C) :
    cokernelComparison (H ⋙ J) A =
      J.map (cokernelComparison H A) ≫ cokernelComparison J (A ⋙ H) := by
  apply (cancel_epi ((H ⋙ J).map (sequentialLimOneπ A))).1
  have hR : (H ⋙ J).map (sequentialLimOneπ A) ≫
        (J.map (cokernelComparison H A) ≫ cokernelComparison J (A ⋙ H)) =
      productComparison (H ⋙ J) A ≫ sequentialLimOneπ (A ⋙ H ⋙ J) := by
    calc
      (H ⋙ J).map (sequentialLimOneπ A) ≫
          (J.map (cokernelComparison H A) ≫ cokernelComparison J (A ⋙ H)) =
        J.map (H.map (sequentialLimOneπ A) ≫ cokernelComparison H A) ≫
          cokernelComparison J (A ⋙ H) := by rw [J.map_comp, Category.assoc] <;> rfl
      _ = J.map (productComparison H A ≫ sequentialLimOneπ (A ⋙ H)) ≫
          cokernelComparison J (A ⋙ H) := by rw [cokernelComparison_π]
      _ = J.map (productComparison H A) ≫ productComparison J (A ⋙ H) ≫
          sequentialLimOneπ (A ⋙ H ⋙ J) := by
        rw [J.map_comp, Category.assoc, cokernelComparison_π] <;> rfl
      _ = productComparison (H ⋙ J) A ≫ sequentialLimOneπ (A ⋙ H ⋙ J) := by
        rw [← Category.assoc, ← productComparison_comp]
  exact (cokernelComparison_π (H ⋙ J) A).trans hR.symm

end Composition

/-- The earned inverse retains the actual original quotient and inverse-product maps. -/
@[reassoc]
theorem cokernelComparison_inv_π (A : ℕᵒᵖ ⥤ C)
    [PreservesLimit (Discrete.functor (fun m : ℕ => A.obj (op m))) H] :
    sequentialLimOneπ (A ⋙ H) ≫ inv (cokernelComparison H A) =
      inv (productComparison H A) ≫ H.map (sequentialLimOneπ A) := by
  let e := asIso (cokernelComparison H A)
  let p := asIso (productComparison H A)
  change sequentialLimOneπ (A ⋙ H) ≫ e.inv = p.inv ≫ H.map (sequentialLimOneπ A)
  have h := congrArg (fun f => p.inv ≫ f) (cokernelComparison_π H A)
  change p.inv ≫ (H.map (sequentialLimOneπ A) ≫ e.hom) =
    p.inv ≫ (p.hom ≫ sequentialLimOneπ (A ⋙ H)) at h
  have hπ : p.inv ≫ H.map (sequentialLimOneπ A) ≫ e.hom =
      sequentialLimOneπ (A ⋙ H) := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h
  apply (cancel_mono e.hom).1
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hπ.symm

end CategoryTheory.Limits.SequentialRoos
