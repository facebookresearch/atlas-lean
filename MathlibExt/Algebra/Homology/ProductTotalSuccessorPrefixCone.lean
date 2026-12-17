/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSuccessorCone
public import MathlibExt.CategoryTheory.Limits.Shapes.NaturalIntegerCutoffs
public import MathlibExt.Algebra.Homology.ProductTotalPrefixLimit

/-!
# The original product-total cone on nonempty finite prefixes

The already-constructed natural cutoff cone is itself a native initial
restriction of the reversed-integer prefix cone. A further successor
restriction starts at width one and keeps the original product total
as the limit point. Its coordinate is the original width `N + 1` projection.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local notation "σ" => (show Monotone (fun n : ℕ => n + 1) from
  fun _ _ h => Nat.add_le_add_right h 1).functor.op
local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg

/-- The actual width-one-and-later cone retains the original total as its limit point. -/
def productTotalNaturalSuccessorPrefixConeIsLimit :
    IsLimit (((productTotalNativePrefixCone M hneg).whisker naturalIntegerCutoffs).whisker σ) :=
  isLimitNatAddOneWhisker ((productTotalNativePrefixCone M hneg).whisker naturalIntegerCutoffs)
    ((Functor.Initial.isLimitWhiskerEquiv naturalIntegerCutoffs
      (productTotalNativePrefixCone M hneg)).symm (productTotalNativePrefixConeIsLimit M hneg))

/-- The native successor cone reads the original total-to-prefix coordinate. -/
theorem productTotalNaturalSuccessorPrefixCone_projection_f (N : ℕ) (i : ℤ) :
    letI : ∀ n : ℤ, HasProduct (productTotalNatFamily M n) :=
      fun n => productTotalNatHasProduct M hneg n
    ((((productTotalNativePrefixCone M hneg).whisker naturalIntegerCutoffs).whisker σ).π.app
      (op N)).f i =
      productPrefixProjection K X χ (N + 1) i := by
  letI : ∀ n : ℤ, HasProduct (productTotalNatFamily M n) :=
    fun n => productTotalNatHasProduct M hneg n
  rfl

end HomologicalComplex₂
