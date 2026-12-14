/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Opposites
public import MathlibExt.Algebra.Homology.TensorSignsDownInt

/-!
# Source totals from the actual diagonal product families

Original unbounded hypercohomology hypotheses give a mapped total in the
target category. They do not give these source-category products. This
construction names the actual missing source families, without replacing
them by a global products or exact-products assumption. It supplies total
existence only and makes no augmentation quasi-isomorphism assertion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {β : Type w}

def actualProductDualCofan (f : β → C) [HasProduct f] : Cofan (fun i => Opposite.op (f i)) :=
  Cofan.mk (Opposite.op (limit (Discrete.functor f))) (fun i => (Pi.π f i).op)

def actualProductDualCofanIsColimit (f : β → C) [HasProduct f] :
    IsColimit (actualProductDualCofan f) where
  desc s := (Pi.lift (fun i => (s.ι.app (Discrete.mk i)).unop)).op
  fac s j := by
    rcases j with ⟨i⟩
    change (Pi.π f i).op ≫ (Pi.lift (fun k => (s.ι.app (Discrete.mk k)).unop)).op =
      s.ι.app (Discrete.mk i)
    rw [← op_comp, Pi.lift_comp_π]
  uniq s m hm := by
    have h : Pi.lift (fun i => (s.ι.app (Discrete.mk i)).unop) = m.unop := by
      apply Pi.hom_ext
      intro i
      rw [Pi.lift_comp_π]
      simpa only [unop_comp, Quiver.Hom.unop_op] using
        (congrArg Quiver.Hom.unop (hm (Discrete.mk i))).symm
    simpa only [Quiver.Hom.op_unop] using congrArg Quiver.Hom.op h.symm

theorem hasCoproduct_actual_opFamily_of_hasProduct (f : β → C) [HasProduct f] :
    HasCoproduct (fun i => Opposite.op (f i)) :=
  ⟨⟨⟨actualProductDualCofan f, actualProductDualCofanIsColimit f⟩⟩⟩

end CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (K : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))

def actualDiagonalProductFamily (n : ℤ) :
    (ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) ⁻¹' {n}) → C :=
  fun i => Opposite.unop ((K.X i.1.1).X i.1.2)

/-- Products of the actual source diagonal families earn the chosen total.
This condition is separate from the original mapped-total hypothesis. -/
theorem hasTotal_of_actualDiagonalProducts
    (h : ∀ n : ℤ, HasProduct (K.actualDiagonalProductFamily n)) : K.HasTotal (.down ℤ) := by
  intro n
  letI := h n
  change HasCoproduct (fun i => Opposite.op (K.actualDiagonalProductFamily n i))
  exact hasCoproduct_actual_opFamily_of_hasProduct (K.actualDiagonalProductFamily n)

end HomologicalComplex₂
