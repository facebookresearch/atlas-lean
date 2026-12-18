/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SequentialMilnorNaturality
public import MathlibExt.Algebra.Homology.ProductTotalMilnor
public import MathlibExt.Algebra.Homology.ProductTotalPrefixLimitNaturality

/-!
# Milnor sequences of the original coefficient-complex families

The given bicomplex family acts through its original native unop-total maps
and the computed coefficient-prefix tower maps. The original natural-depth
limit charts retain those complex maps. Native object transport therefore
puts the Milnor maps on the same original total homology, with the concrete
lim-one and integer-prefix homology-limit components.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC uJ vJ

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {J : Type uJ} [Category.{vJ} J]
  (M : J ⥤ HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  [∀ j, (M.obj j).HasTotal (.down ℤ)]
  (hneg : ∀ (j : J) (p q : ℤ), q < 0 → IsZero (((M.obj j).X p).X q))

local notation "K" => productTotalCoefficientComplexFunctor M
local notation "X" => productTotalCoefficientCellFunctor M
local notation "χ" => fun j i => productTotalNatTermIso (M.obj (unop j)) (hneg (unop j)) i
local notation "b" => fun j => productTotalNatDiagonal (M.obj (unop j))
local notation "a" => fun j => productTotalNatEarlier (M.obj (unop j))
local notation "hr" => fun j => productTotalNatDifferential_rows (M.obj (unop j)) (hneg (unop j))
local notation "hc" => productTotalCoefficient_coordinates M hneg
local notation "H" n => homologyFunctor C (ComplexShape.down ℤ).symm n

local instance milnorCoefficientProducts : ∀ (j : Jᵒᵖ) (i : ℤ), HasProduct (X.obj j i) :=
  fun j i => productTotalNatHasProduct (M.obj (unop j)) (hneg (unop j)) i

local notation "PF" N => countableProductPrefixCoefficientFunctor K X χ b a hr hc N
local notation "α" f => countableProductPrefixCoefficientTowerMap K X χ b a hr hc f
local notation "L" j => productTotalNatPrefixLimitIso (M.obj (unop j)) (hneg (unop j))

/-- The actual original coefficient maps act on the natural-prefix towers. -/
def productTotalCoefficientNatPrefixFunctor : Jᵒᵖ ⥤
    (ℕᵒᵖ ⥤ CochainComplex C ℤ) where
  obj j := productTotalNatPrefixFunctor (M.obj (unop j)) (hneg (unop j))
  map f := Functor.whiskerLeft nonnegativePrefixEmbedding (α f)
  map_id j := by
    apply NatTrans.ext
    funext m
    change (PF (unop m)).map (𝟙 j) = 𝟙 _
    exact (PF (unop m)).map_id j
  map_comp f g := by
    apply NatTrans.ext
    funext m
    change (PF (unop m)).map (f ≫ g) = (PF (unop m)).map f ≫ (PF (unop m)).map g
    exact (PF (unop m)).map_comp f g

local notation "A" => productTotalCoefficientNatPrefixFunctor M hneg

/-- The original coefficient complex map commutes with every original prefix projection. -/
@[reassoc]
theorem productTotalCoefficientNatPrefix_projection {j k : Jᵒᵖ} (f : j ⟶ k) (m : ℕ) :
    K.map f ≫ productTotalPrefixProjection (M.obj (unop k)) (hneg (unop k)) m =
      productTotalPrefixProjection (M.obj (unop j)) (hneg (unop j)) m ≫
        (A.map f).app (op m) :=
  (countableProductPrefixCoefficientProjection K X χ b a hr hc m).naturality f

/-- The actual natural-depth limit chart retains the original cochain projection. -/
@[reassoc (attr := simp)]
theorem productTotalNatPrefixLimitIso_hom_projection (j : Jᵒᵖ) (m : ℕ) :
    (L j).hom ≫ productTotalPrefixProjection (M.obj (unop j)) (hneg (unop j)) m =
      limit.π (A.obj j) (op m) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (op m)

/-- Native natural-prefix limit maps are the original unop-total coefficient maps. -/
@[reassoc]
theorem productTotalCoefficientNatPrefixLimitMap_chart {j k : Jᵒᵖ} (f : j ⟶ k) :
    limMap (A.map f) ≫ (L k).hom = (L j).hom ≫ K.map f := by
  apply (productTotalNatPrefixConeIsLimit (M.obj (unop k)) (hneg (unop k))).hom_ext
  rintro ⟨m⟩
  change (limMap (A.map f) ≫ (L k).hom) ≫
      productTotalPrefixProjection (M.obj (unop k)) (hneg (unop k)) m =
    ((L j).hom ≫ K.map f) ≫
      productTotalPrefixProjection (M.obj (unop k)) (hneg (unop k)) m
  rw [Category.assoc, productTotalNatPrefixLimitIso_hom_projection, limMap_π]
  rw [Category.assoc, productTotalCoefficientNatPrefix_projection,
    ← Category.assoc, productTotalNatPrefixLimitIso_hom_projection]

section Products

variable [HasCountableProducts C]

attribute [local instance] HomologicalComplex.complexCountableProductsForRoos
  HomologicalComplex.milnorTowerLimits HomologicalComplex.milnorComplexTowerLimits

local instance coefficientIntLimits : HasLimitsOfShape (OrderDual ℤ) C :=
  Functor.Initial.hasLimitsOfShape_of_initial nonnegativePrefixEmbedding

local notation "eR" j n => productTotalPrefixHomologyNatToIntIso
  (M.obj (unop j)) (hneg (unop j)) n

/-- The ordinary initial-depth limit comparison commutes with the original coefficient maps. -/
@[reassoc]
theorem productTotalCoefficientHomologyDepthIso_naturality
    {j k : Jᵒᵖ} (f : j ⟶ k) (n : ℤ) :
    limMap (Functor.whiskerRight (A.map f) (H n)) ≫ (eR k n).hom =
      (eR j n).hom ≫ limMap (Functor.whiskerRight (α f) (H n)) := by
  exact (Functor.Initial.limIso (E := C) nonnegativePrefixEmbedding).hom.naturality
    (Functor.whiskerRight (α f) (H n))

/-- The actual tower transformation gives the original raw Roos sequence map. -/
def productTotalCoefficientRoosMap {j k : Jᵒᵖ} (f : j ⟶ k) :
    sequentialLimitShortComplex (A.obj j) ⟶ sequentialLimitShortComplex (A.obj k) :=
  HomologicalComplex.sequentialComplexRoosMap (A.map f)

section ExactProducts

variable [HasExactLimitsOfShape (Discrete ℕ) C]

local notation "s" => fun j => productTotalNatPrefixSection (M.obj (unop j)) (hneg (unop j))
local notation "hs" => fun j =>
  productTotalNatPrefixSection_transition (M.obj (unop j)) (hneg (unop j))
local notation "S" j n => productTotalMilnorShortComplex (M.obj (unop j)) (hneg (unop j)) n

/-- Native object transport puts the Milnor family on the same original total homology. -/
def productTotalCoefficientMilnorFunctor (n : ℤ) : Jᵒᵖ ⥤ ShortComplex C :=
  Functor.copyObj (HomologicalComplex.sequentialMilnorFamily A s hs n)
    (fun j => S j n)
    (fun j => productTotalMilnorShortComplexIso (M.obj (unop j)) (hneg (unop j)) n)

/-- Every original coefficient-family object retains the actual Milnor short exact sequence. -/
theorem productTotalCoefficientMilnorFunctor_shortExact (n : ℤ) (j : Jᵒᵖ) :
    ((productTotalCoefficientMilnorFunctor M hneg n).obj j).ShortExact :=
  productTotalMilnorShortComplex_shortExact (M.obj (unop j)) (hneg (unop j)) n

/-- The first component is the concrete lim-one functor map of original prefix homology. -/
@[simp]
theorem productTotalCoefficientMilnorFunctor_map_τ₁
    (n : ℤ) {j k : Jᵒᵖ} (f : j ⟶ k) :
    ((productTotalCoefficientMilnorFunctor M hneg n).map f).τ₁ =
      sequentialLimOneMap (Functor.whiskerRight (A.map f) (H (n - 1))) := by
  change 𝟙 _ ≫ sequentialLimOneMap (Functor.whiskerRight (A.map f) (H (n - 1))) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The middle component is homology of the original native total coefficient map. -/
@[simp]
theorem productTotalCoefficientMilnorFunctor_map_τ₂
    (n : ℤ) {j k : Jᵒᵖ} (f : j ⟶ k) :
    ((productTotalCoefficientMilnorFunctor M hneg n).map f).τ₂ = homologyMap (K.map f) n := by
  change homologyMap (L j).inv n ≫ homologyMap (limMap (A.map f)) n ≫
      homologyMap (L k).hom n = _
  rw [← homologyMap_comp, ← homologyMap_comp,
    productTotalCoefficientNatPrefixLimitMap_chart, Iso.inv_hom_id_assoc]

/-- The last component is the native limit map of the original integer-prefix homology. -/
@[simp]
theorem productTotalCoefficientMilnorFunctor_map_τ₃
    (n : ℤ) {j k : Jᵒᵖ} (f : j ⟶ k) :
    ((productTotalCoefficientMilnorFunctor M hneg n).map f).τ₃ =
      limMap (Functor.whiskerRight (α f) (H n)) := by
  change (eR j n).inv ≫ limMap (Functor.whiskerRight (A.map f) (H n)) ≫ (eR k n).hom = _
  rw [productTotalCoefficientHomologyDepthIso_naturality, Iso.inv_hom_id_assoc]

/-- The original lim-one and total-homology maps commute with the actual left Milnor injections. -/
@[reassoc]
theorem productTotalCoefficientMilnor_left_naturality
    (n : ℤ) {j k : Jᵒᵖ} (f : j ⟶ k) :
    sequentialLimOneMap (Functor.whiskerRight (A.map f) (H (n - 1))) ≫ (S k n).f =
      (S j n).f ≫ homologyMap (K.map f) n := by
  have h := ((productTotalCoefficientMilnorFunctor M hneg n).map f).comm₁₂
  rw [productTotalCoefficientMilnorFunctor_map_τ₁,
    productTotalCoefficientMilnorFunctor_map_τ₂] at h
  exact h

/-- The original total and integer-prefix homology maps commute with the actual right reader. -/
@[reassoc]
theorem productTotalCoefficientMilnor_right_naturality
    (n : ℤ) {j k : Jᵒᵖ} (f : j ⟶ k) :
    homologyMap (K.map f) n ≫ (S k n).g =
      (S j n).g ≫ limMap (Functor.whiskerRight (α f) (H n)) := by
  have h := ((productTotalCoefficientMilnorFunctor M hneg n).map f).comm₂₃
  rw [productTotalCoefficientMilnorFunctor_map_τ₂,
    productTotalCoefficientMilnorFunctor_map_τ₃] at h
  exact h

end ExactProducts
end Products

end HomologicalComplex₂
