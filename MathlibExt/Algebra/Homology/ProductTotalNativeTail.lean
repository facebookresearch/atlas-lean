/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalNatRows
public import MathlibExt.Algebra.Homology.CountableProductTail

/-!
# Native tails of the original unbounded product total

The given total, actual negative-resolution vanishing, and native signed
differential equations earn every product chart and finite-row formula.
They therefore construct the monomorphic tail diagram of the original
unop total. No additional coordinate chart, upper bound or product
preservation property of a functor is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

/-- The actual original unop product total has its computed native tail diagram. -/
def productTotalNativeTailFunctor :
    OrderDual ℤ ⥤ HomologicalComplex C (ComplexShape.down ℤ).symm := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  exact HomologicalComplex.countableProductTailFunctor ((M.total (.down ℤ)).unop)
    (productTotalNatFamily M) (productTotalNatTermIso M hneg)
    (productTotalNatDiagonal M) (productTotalNatEarlier M)
    (productTotalNatDifferential_rows M hneg)

/-- All original product-total tail maps are monomorphisms. -/
instance productTotalNativeTailFunctor_map_mono {i j : OrderDual ℤ} (f : i ⟶ j) :
    Mono ((productTotalNativeTailFunctor M hneg).map f) := by
  letI : ∀ n, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  change Mono ((HomologicalComplex.countableProductTailFunctor ((M.total (.down ℤ)).unop)
    (productTotalNatFamily M) (productTotalNatTermIso M hneg)
    (productTotalNatDiagonal M) (productTotalNatEarlier M)
    (productTotalNatDifferential_rows M hneg)).map f)
  infer_instance

end HomologicalComplex₂
