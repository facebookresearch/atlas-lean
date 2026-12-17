/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductPrefixLimit
public import MathlibExt.Algebra.Homology.ProductTotalNativeTail

/-!
# Completion of the original product total by its finite prefixes

The earned Nat coordinates and signed row formulas of the given unop total
instantiate the original product-prefix tower. Its limiting cone has that
same total complex as its point. The comparison with the chosen limit
retains every original cochain prefix map and every original total projection.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

def productTotalPrefix_family_hasProduct (n : ℤ) :
    HasProduct (productTotalNatFamily M n) :=
  productTotalNatHasProduct M hneg n

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "h" => productTotalNatDifferential_rows M hneg

/-- All finite prefixes are computed from the original chosen unop total. -/
def productTotalNativePrefixFunctor :
    OrderDual ℤ ⥤ HomologicalComplex C (ComplexShape.down ℤ).symm :=
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalPrefix_family_hasProduct M hneg i
  countableProductPrefixFunctor K X χ b a h

local notation "F" => productTotalNativePrefixFunctor M hneg

/-- The cone point is the actual original total and its legs are its cochain projections. -/
def productTotalNativePrefixCone : Cone F :=
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalPrefix_family_hasProduct M hneg i
  countableProductPrefixCone K X χ b a h

/-- The original product total is the inverse limit of its computed finite prefixes. -/
def productTotalNativePrefixConeIsLimit : IsLimit (productTotalNativePrefixCone M hneg) :=
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalPrefix_family_hasProduct M hneg i
  countableProductPrefixConeIsLimit K X χ b a h

/-- The actual product-total prefix tower has a limit. -/
instance productTotalNativePrefixFunctor_hasLimit : HasLimit F :=
  HasLimit.mk ⟨productTotalNativePrefixCone M hneg,
    productTotalNativePrefixConeIsLimit M hneg⟩

/-- The chosen limit is canonically the same original unop total complex. -/
def productTotalNativePrefixLimitIso : limit F ≅ K :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit F) (productTotalNativePrefixConeIsLimit M hneg)

/-- The original total maps to the chosen limit by its actual finite-prefix projections. -/
@[reassoc (attr := simp)]
theorem productTotalNativePrefixLimitIso_inv_projection (z : OrderDual ℤ) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalPrefix_family_hasProduct M hneg i
    (productTotalNativePrefixLimitIso M hneg).inv ≫ limit.π F z =
      countableProductPrefixProjection K X χ b a h (z : ℤ).toNat :=
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalPrefix_family_hasProduct M hneg i
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ z

/-- Every finite-limit coordinate is the original native total projection. -/
theorem productTotalNativePrefixLimitIso_inv_coordinate (i : ℤ)
    (z : OrderDual ℤ) (k : Fin (z : ℤ).toNat) :
    (productTotalNativePrefixLimitIso M hneg).inv.f i ≫ (limit.π F z).f i ≫
        Pi.π (fun l : Fin (z : ℤ).toNat => productTotalNatFamily M i l.val) k =
      productTotalNatProjection M i k.val := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalPrefix_family_hasProduct M hneg i
  have h₀ := congrArg (fun f => f.f i)
    (productTotalNativePrefixLimitIso_inv_projection M hneg z)
  have hπ := congrArg (fun f => f ≫
    Pi.π (fun l : Fin (z : ℤ).toNat => productTotalNatFamily M i l.val) k) h₀
  simpa only [comp_f, countableProductPrefixProjection_f, Pi.finitePrefixProjection,
    Category.assoc, Pi.map'_comp_π, Category.comp_id,
    productTotalNatTermIso_hom_π] using hπ

end HomologicalComplex₂
