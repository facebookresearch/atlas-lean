/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.FirstQuadrantTotalCompatibility
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# The actual bounded total of projective cells

The original total degree object is the native coproduct of its
original cells. Native projectivity of that coproduct gives
injectivity after unop. The actual horizontal and resolution
support then makes the original unop total bounded below. Native
K-injectivity of bounded injective complexes applies directly,
without exactness of products or a supplied total-model Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    [TotalComplexShape (.down ℤ) (.down ℤ) (.down ℤ)]

/-- The original total degree object is projective when all its original cells are projective. -/
theorem projective_total_X (M : HomologicalComplex₂ C (.down ℤ) (.down ℤ))
    [M.HasTotal (.down ℤ)]
    (hP : ∀ p q : ℤ, Projective ((M.X p).X q)) (n : ℤ) :
    Projective ((M.total (.down ℤ)).X n) := by
  let X := M.toGradedObject.mapObjFun
    (ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ)) n
  letI : ∀ i, Projective (X i) := fun i => hP i.1.1 i.1.2
  change Projective (∐ X)
  infer_instance

/-- Native unop turns the same actual total degree objects into injective objects. -/
theorem injective_unop_total_X (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
    [M.HasTotal (.down ℤ)]
    (hP : ∀ p q : ℤ, Projective ((M.X p).X q)) (n : ℤ) :
    Injective (((M.total (.down ℤ)).unop).X n) := by
  letI : Projective ((M.total (.down ℤ)).X n) := projective_total_X M hP n
  change Injective (Opposite.unop ((M.total (.down ℤ)).X n))
  infer_instance

omit [TotalComplexShape (.down ℤ) (.down ℤ) (.down ℤ)] in
/-- Original support and original projective cells earn K-injectivity of the same bounded total. -/
theorem isKInjective_unop_total_of_projective_cells_of_bound
    [(ComplexShape.down ℤ).TensorSigns]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
    (a : ℤ) (hP : ∀ p q : ℤ, Projective ((M.X p).X q))
    (hlow : ∀ p q : ℤ, p < a → IsZero ((M.X p).X q))
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q)) :
    ((M.total (.down ℤ)).unop).IsKInjective := by
  letI : ∀ n : ℤ, Injective (((M.total (.down ℤ)).unop).X n) :=
    injective_unop_total_X M hP
  letI : ((M.total (.down ℤ)).unop).IsStrictlyGE a := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    exact (isZero_total_X_of_horizontal_bound M a hlow hneg n hn).unop
  exact CochainComplex.isKInjective_of_injective (M.total (.down ℤ)).unop a

end HomologicalComplex₂
