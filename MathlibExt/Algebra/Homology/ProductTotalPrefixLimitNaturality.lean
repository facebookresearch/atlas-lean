/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductPrefixLimitNaturality
public import MathlibExt.Algebra.Homology.ProductTotalPrefixLimit

/-!
# Original total coefficient maps through the prefix inverse limits

A given family of bicomplexes with specified totals gives the original
contravariant unop-total coefficient functor. Native total-map injection
naturality proves the original cell-projection equation. The earned Nat
product charts then instantiate the coefficient inverse-limit construction.

The resulting natural comparison recovers the original native total map and
each original total-cell projection. Only the actual given totals and lower
negative-resolution vanishing are used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uJ vJ

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {J : Type uJ} [Category.{vJ} J]
  (M : J ⥤ HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  [∀ j, (M.obj j).HasTotal (.down ℤ)]

/-- The original given totals and native total maps, read after unop. -/
def productTotalCoefficientComplexFunctor :
    Jᵒᵖ ⥤ HomologicalComplex C (ComplexShape.down ℤ).symm where
  obj j := ((M.obj (Opposite.unop j)).total (.down ℤ)).unop
  map f := (HomologicalComplex.unopFunctor C (.down ℤ)).map
    (total.map (M.map f.unop) (.down ℤ)).op
  map_id j := by
    simp only [unop_id, M.map_id, total.map_id, op_id, Functor.map_id]
  map_comp f g := by
    simp only [unop_comp, M.map_comp, total.map_comp, op_comp, Functor.map_comp]

/-- The original diagonal cells form the same contravariant coefficient family. -/
def productTotalCoefficientCellFunctor : Jᵒᵖ ⥤ (ℤ → ℕ → C) where
  obj j := productTotalNatFamily (M.obj (Opposite.unop j))
  map f i r := (((M.map f.unop).f (i - (r : ℤ))).f (r : ℤ)).unop
  map_id j := by
    funext i r
    simp only [unop_id, M.map_id, HomologicalComplex.id_f]
  map_comp f g := by
    funext i r
    simp only [unop_comp, M.map_comp, HomologicalComplex.comp_f]

local notation "K" => productTotalCoefficientComplexFunctor M
local notation "X" => productTotalCoefficientCellFunctor M

/-- Native injection naturality gives the actual original total-cell projection square. -/
@[reassoc]
theorem productTotalCoefficient_projection {j k : Jᵒᵖ} (f : j ⟶ k) (i : ℤ) (r : ℕ) :
    (K.map f).f i ≫ productTotalNatProjection (M.obj (Opposite.unop k)) i r =
      productTotalNatProjection (M.obj (Opposite.unop j)) i r ≫ X.map f i r := by
  let φ := M.map f.unop
  change ((total.map φ (.down ℤ)).f i).unop ≫
      ((M.obj (Opposite.unop k)).ιTotal (.down ℤ) (i - (r : ℤ)) (r : ℤ) i
        (by omega)).unop =
    ((M.obj (Opposite.unop j)).ιTotal (.down ℤ) (i - (r : ℤ)) (r : ℤ) i
      (by omega)).unop ≫ ((φ.f (i - (r : ℤ))).f (r : ℤ)).unop
  have h := HomologicalComplex₂.ιTotal_map
    (K := M.obj (Opposite.unop k)) (L := M.obj (Opposite.unop j))
    (φ := φ) (c₁₂ := ComplexShape.down ℤ) (i - (r : ℤ)) (r : ℤ) i (by omega)
  simpa only [unop_comp] using congrArg Quiver.Hom.unop h

section LowerSupport

variable (hneg : ∀ (j : J) (p q : ℤ), q < 0 → IsZero (((M.obj j).X p).X q))

local instance productTotalCoefficientProducts :
    ∀ (j : Jᵒᵖ) (i : ℤ), HasProduct (X.obj j i) :=
  fun j i => productTotalNatHasProduct (M.obj (Opposite.unop j))
    (hneg (Opposite.unop j)) i

local notation "χ" j i => productTotalNatTermIso (M.obj (Opposite.unop j))
  (hneg (Opposite.unop j)) i
local notation "b" j => productTotalNatDiagonal (M.obj (Opposite.unop j))
local notation "a" j => productTotalNatEarlier (M.obj (Opposite.unop j))
local notation "hrow" => fun j => productTotalNatDifferential_rows
  (M.obj (Opposite.unop j)) (hneg (Opposite.unop j))

/-- The original earned product charts retain the native coefficient map on every cell. -/
theorem productTotalCoefficient_coordinates {j k : Jᵒᵖ} (f : j ⟶ k) (i : ℤ) (r : ℕ) :
    (K.map f).f i ≫ (χ k i).hom ≫ Pi.π (X.obj k i) r =
      (χ j i).hom ≫ Pi.π (X.obj j i) r ≫ X.map f i r := by
  calc
    _ = (K.map f).f i ≫ productTotalNatProjection (M.obj (Opposite.unop k)) i r := by
      rw [productTotalNatTermIso_hom_π]
    _ = productTotalNatProjection (M.obj (Opposite.unop j)) i r ≫ X.map f i r :=
      productTotalCoefficient_projection M f i r
    _ = _ := by
      rw [← Category.assoc, productTotalNatTermIso_hom_π]

local notation "hcoeff" => productTotalCoefficient_coordinates M hneg

/-- Specified inverse limits of the original total prefixes carry the actual coefficient maps. -/
def productTotalCoefficientPrefixLimitFunctor :
    Jᵒᵖ ⥤ HomologicalComplex C (ComplexShape.down ℤ).symm :=
  countableProductPrefixCoefficientLimitFunctor K X χ b a hrow hcoeff

/-- The actual coefficient inverse limits are naturally the same original unop totals. -/
def productTotalCoefficientPrefixLimitNatIso :
    productTotalCoefficientPrefixLimitFunctor M hneg ≅ K :=
  countableProductPrefixCoefficientLimitNatIso K X χ b a hrow hcoeff

local notation "LF" => productTotalCoefficientPrefixLimitFunctor M hneg
local notation "L" => productTotalCoefficientPrefixLimitNatIso M hneg
local notation "F" j => productTotalNativePrefixFunctor (M.obj (Opposite.unop j))
  (hneg (Opposite.unop j))

/-- In the original total charts, the native inverse-limit coefficient map is total.map unop. -/
theorem productTotalCoefficientPrefixLimitMap_original {j k : Jᵒᵖ} (f : j ⟶ k) :
    L.inv.app j ≫ LF.map f ≫ L.hom.app k =
      (HomologicalComplex.unopFunctor C (.down ℤ)).map
        (total.map (M.map f.unop) (.down ℤ)).op :=
  countableProductPrefixCoefficientLimitMap_original K X χ b a hrow hcoeff f

/-- The original total enters before comparison and retains every target finite-prefix map. -/
@[reassoc]
theorem productTotalCoefficientPrefixLimitMap_projection {j k : Jᵒᵖ} (f : j ⟶ k)
    (z : OrderDual ℤ) :
    L.inv.app j ≫ LF.map f ≫ limit.π (F k) z =
      K.map f ≫ countableProductPrefixProjection
        (K.obj k) (X.obj k) (χ k) (b k) (a k) (hrow k) (z : ℤ).toNat :=
  countableProductPrefixCoefficientLimitMap_original_projection
    K X χ b a hrow hcoeff f z

/-- A tuple in the original total, before any limit comparison, retains its original cell value. -/
theorem productTotalCoefficientPrefixLimitMap_tuple {j k : Jᵒᵖ} (f : j ⟶ k)
    (i : ℤ) (z : OrderDual ℤ) (n : Fin (z : ℤ).toNat) {Z : C}
    (v : Z ⟶ ((M.obj (Opposite.unop j)).total (.down ℤ)).unop.X i) :
    v ≫ (L.inv.app j).f i ≫ (LF.map f).f i ≫ (limit.π (F k) z).f i ≫
        Pi.π (fun l : Fin (z : ℤ).toNat => X.obj k i l.val) n =
      v ≫ productTotalNatProjection (M.obj (Opposite.unop j)) i n.val ≫
        (((M.map f.unop).f (i - (n.val : ℤ))).f (n.val : ℤ)).unop := by
  have h := congrArg
    (fun g : K.obj j ⟶ (F k).obj z =>
      g.f i ≫ Pi.π (fun l : Fin (z : ℤ).toNat => X.obj k i l.val) n)
    (productTotalCoefficientPrefixLimitMap_projection M hneg f z)
  have hp :
      (L.inv.app j).f i ≫ (LF.map f).f i ≫ (limit.π (F k) z).f i ≫
          Pi.π (fun l : Fin (z : ℤ).toNat => X.obj k i l.val) n =
        (K.map f).f i ≫ productTotalNatProjection (M.obj (Opposite.unop k)) i n.val := by
    simpa only [comp_f, countableProductPrefixProjection_f, Pi.finitePrefixProjection,
      Category.assoc, Pi.map'_comp_π, Category.comp_id, productTotalNatTermIso_hom_π] using h
  calc
    _ = v ≫ (K.map f).f i ≫
        productTotalNatProjection (M.obj (Opposite.unop k)) i n.val := by
          simpa only [Category.assoc] using congrArg (fun g => v ≫ g) hp
    _ = _ := by rw [productTotalCoefficient_projection]

end LowerSupport

end HomologicalComplex₂

