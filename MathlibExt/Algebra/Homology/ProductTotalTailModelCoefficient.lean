/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalTailModelEInt
public import MathlibExt.Algebra.Homology.ProductTotalPrefixLimitNaturality
public import MathlibExt.Algebra.Homology.CountableProductPrefixCoefficients
public import MathlibExt.Algebra.Homology.ResolutionProductTailComplexSpectralMaps

/-!
# Original coefficient maps through the native tail model

An actual bicomplex diagram induces its original contravariant total and cell maps.
The computed prefix projections and their native kernel maps retain those maps.
The original resolution-tail map therefore commutes with the earned tail-model
isomorphism, by cancellation against the same original kernel inclusion.

The coefficient maps also commute with every integer cutoff. Extending by zero
at the bottom and the same original total map at the top gives the full interval
diagram square. No model compatibility or coefficient isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

universe uC vC uJ vJ

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {J : Type uJ} [Category.{vJ} J]
  (A : J ⥤ HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  [∀ j, (A.obj j).HasTotal (.down ℤ)]
  (hnegA : ∀ (j : J) (i r : ℤ), r < 0 → IsZero (((A.obj j).X i).X r))

local notation "M" j => A.obj (Opposite.unop j)
local notation "hM" j => hnegA (Opposite.unop j)
local notation "K" => productTotalCoefficientComplexFunctor A
local notation "X" => productTotalCoefficientCellFunctor A
local notation "χ" => fun j n => productTotalNatTermIso (M j) (hM j) n
local notation "b" => fun j => productTotalNatDiagonal (M j)
local notation "a" => fun j => productTotalNatEarlier (M j)
local notation "hr" => fun j => productTotalNatDifferential_rows (M j) (hM j)
local notation "hc" => productTotalCoefficient_coordinates A hnegA
local notation "pM" j p => productTotalTailPrefixProjection (M j) (hM j) p
local notation "eM" j p => productTotalTailModelIso (M j) (hM j) p

local instance productTotalModelCoefficientProducts :
    ∀ (j : Jᵒᵖ) (n : ℤ), HasProduct (X.obj j n) :=
  fun j n => productTotalNatHasProduct (M j) (hM j) n

local notation "TF" p =>
  countableProductTailCoefficientFunctor K X χ b a hr hc (Int.toNat p)
local notation "ψ" f => countableProductPrefixCoefficientTowerMap K X χ b a hr hc f

/-- The coefficient-family total map is the original totalization and opposition map. -/
theorem productTotalModelCoefficientMap_eq_original {j k : Jᵒᵖ} (f : j ⟶ k) :
    K.map f = oppositeTotalMap (A.map f.unop) := rfl

/-- Every original total coordinate retains the same coefficient cell map. -/
@[reassoc]
theorem productTotalModelCoefficientMap_projection {j k : Jᵒᵖ} (f : j ⟶ k)
    (n : ℤ) (r : ℕ) :
    (K.map f).f n ≫ productTotalNatProjection (M k) n r =
      productTotalNatProjection (M j) n r ≫ X.map f n r := by
  change (oppositeTotalMap (A.map f.unop)).f n ≫
      (M k).oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega) =
    (M j).oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega) ≫
      (((A.map f.unop).f (n - (r : ℤ))).f (r : ℤ)).unop
  exact oppositeTotalMap_projection (A.map f.unop) (n - (r : ℤ)) (r : ℤ) n (by omega)

/-- The original total and finite-prefix maps form the actual prefix projection square. -/
@[reassoc]
theorem productTotalModelCoefficientMap_prefix {j k : Jᵒᵖ} (f : j ⟶ k) (p : ℤ) :
    K.map f ≫ pM k p = pM j p ≫ (ψ f).app (p : OrderDual ℤ) :=
  (countableProductPrefixCoefficientConeMap K X χ b a hr hc f).w (p : OrderDual ℤ)

/-- The existing native kernel coefficient functor maps every original integer tail. -/
def productTotalNativeTailCoefficientHom {j k : Jᵒᵖ} (f : j ⟶ k) (p : ℤ) :
    (productTotalNativeTailFunctor (M j) (hM j)).obj (p : OrderDual ℤ) ⟶
      (productTotalNativeTailFunctor (M k) (hM k)).obj (p : OrderDual ℤ) :=
  (TF p).map f

/-- The native coefficient map preserves the original tail inclusion into its total. -/
@[reassoc (attr := simp)]
theorem productTotalNativeTailCoefficientHom_ι {j k : Jᵒᵖ} (f : j ⟶ k) (p : ℤ) :
    productTotalNativeTailCoefficientHom A hnegA f p ≫ kernel.ι (pM k p) =
      kernel.ι (pM j p) ≫ K.map f :=
  countableProductTailCoefficientFunctor_map_ι K X χ b a hr hc p.toNat f

/-- Raw native tail coordinates retain the original total coefficient square. -/
@[reassoc]
theorem productTotalNativeTailCoefficientHom_projection {j k : Jᵒᵖ} (f : j ⟶ k)
    (p n : ℤ) (r : ℕ) :
    (productTotalNativeTailCoefficientHom A hnegA f p).f n ≫
        (kernel.ι (pM k p)).f n ≫ productTotalNatProjection (M k) n r =
      (kernel.ι (pM j p)).f n ≫ productTotalNatProjection (M j) n r ≫ X.map f n r := by
  have hi := congrArg (fun g => g.f n) (productTotalNativeTailCoefficientHom_ι A hnegA f p)
  simp only [HomologicalComplex.comp_f] at hi
  rw [← Category.assoc, hi, Category.assoc,
    productTotalModelCoefficientMap_projection A f n r]

/-- Coefficient maps commute with the actual native restriction between any integer cutoffs. -/
@[reassoc]
theorem productTotalNativeTailCoefficientHom_cutoff {j k : Jᵒᵖ} (f : j ⟶ k)
    (p s : ℤ) (hps : p ≤ s) :
    productTotalNativeTailCoefficientHom A hnegA f s ≫
        (productTotalNativeTailFunctor (M k) (hM k)).map
          (homOfLE (show (s : OrderDual ℤ) ≤ (p : OrderDual ℤ) from hps)) =
      (productTotalNativeTailFunctor (M j) (hM j)).map
          (homOfLE (show (s : OrderDual ℤ) ≤ (p : OrderDual ℤ) from hps)) ≫
        productTotalNativeTailCoefficientHom A hnegA f p := by
  apply (cancel_mono (kernel.ι (pM k p))).1
  simp only [Category.assoc, productTotalNativeTailCoefficientHom_ι,
    productTotalNativeTailCoefficientHom_ι_assoc, productTotalNativeTailFunctor_map_ι,
    productTotalNativeTailFunctor_map_ι_assoc]

/-- Identity coefficient arrows retain the same native kernel tail. -/
@[simp]
theorem productTotalNativeTailCoefficientHom_id (j : Jᵒᵖ) (p : ℤ) :
    productTotalNativeTailCoefficientHom A hnegA (𝟙 j) p = 𝟙 _ :=
  (TF p).map_id j

/-- Native tail coefficient maps compose with the original coefficient arrows. -/
theorem productTotalNativeTailCoefficientHom_comp {j k l : Jᵒᵖ}
    (f : j ⟶ k) (g : k ⟶ l) (p : ℤ) :
    productTotalNativeTailCoefficientHom A hnegA (f ≫ g) p =
      productTotalNativeTailCoefficientHom A hnegA f p ≫
        productTotalNativeTailCoefficientHom A hnegA g p :=
  (TF p).map_comp f g

/-- The original resolution-tail map commutes with the earned native kernel model. -/
@[reassoc]
theorem productTotalTailModelIso_coefficient {j k : Jᵒᵖ} (f : j ⟶ k) (p : ℤ) :
    dualResolutionTailHom (A.map f.unop) p ≫ (eM k p).hom =
      (eM j p).hom ≫ productTotalNativeTailCoefficientHom A hnegA f p := by
  apply (cancel_mono (kernel.ι (pM k p))).1
  simp only [Category.assoc, productTotalTailModelIso_hom_ι,
    productTotalTailModelIso_hom_ι_assoc, productTotalNativeTailCoefficientHom_ι]
  change dualResolutionTailHom (A.map f.unop) p ≫ (M k).dualResolutionTailInclusion p =
    (M j).dualResolutionTailInclusion p ≫ oppositeTotalMap (A.map f.unop)
  exact dualResolutionTailHom_inclusion (A.map f.unop) p

/-- The inverse model square preserves the same original resolution-tail coefficient map. -/
@[reassoc]
theorem productTotalTailModelIso_inverse_coefficient {j k : Jᵒᵖ} (f : j ⟶ k) (p : ℤ) :
    productTotalNativeTailCoefficientHom A hnegA f p ≫ (eM k p).inv =
      (eM j p).inv ≫ dualResolutionTailHom (A.map f.unop) p := by
  apply (cancel_mono (eM k p).hom).1
  simpa only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id] using
    (congrArg (fun g => (eM j p).inv ≫ g)
      (productTotalTailModelIso_coefficient A hnegA f p)).symm

/-- The native coefficient map extends with zero bottom and the original total map at top. -/
def productTotalNativeEIntCoefficientHom {j k : Jᵒᵖ} (f : j ⟶ k) :
    productTotalNativeEIntTailFunctor (M j) (hM j) ⟶
      productTotalNativeEIntTailFunctor (M k) (hM k) where
  app i := WithBotTop.rec (𝟙 _) (fun p => productTotalNativeTailCoefficientHom A hnegA f (-p))
    (K.map f) i
  naturality i l g := by
    have hg := leOfHom g
    induction i using WithBotTop.rec <;> induction l using WithBotTop.rec
    all_goals try simp at hg
    all_goals dsimp only [productTotalNativeEIntTailFunctor,
      Functor.integerCoconeEIntExtension]
    all_goals first
      | exact (productTotalNativeTailCoefficientHom_cutoff A hnegA f _ _ (by omega)).symm
      | exact (productTotalNativeTailCoefficientHom_ι A hnegA f _).symm
      | simp only [zero_comp, comp_zero, Category.id_comp, Category.comp_id]

/-- Identity coefficient maps act identically on both endpoints and every finite native tail. -/
@[simp]
theorem productTotalNativeEIntCoefficientHom_id (j : Jᵒᵖ) :
    productTotalNativeEIntCoefficientHom A hnegA (𝟙 j) =
      𝟙 (productTotalNativeEIntTailFunctor (M j) (hM j)) := by
  apply NatTrans.ext
  funext i
  induction i using WithBotTop.rec with
  | bot => rfl
  | coe i => exact productTotalNativeTailCoefficientHom_id A hnegA j (-i)
  | top => exact K.map_id j

/-- Full native interval coefficient maps compose before quotient or homology is taken. -/
theorem productTotalNativeEIntCoefficientHom_comp {j k l : Jᵒᵖ}
    (f : j ⟶ k) (g : k ⟶ l) :
    productTotalNativeEIntCoefficientHom A hnegA (f ≫ g) =
      productTotalNativeEIntCoefficientHom A hnegA f ≫
        productTotalNativeEIntCoefficientHom A hnegA g := by
  apply NatTrans.ext
  funext i
  induction i using WithBotTop.rec with
  | bot => simp only [productTotalNativeEIntCoefficientHom, NatTrans.comp_app, Category.id_comp]
  | coe i => exact productTotalNativeTailCoefficientHom_comp A hnegA f g (-i)
  | top => exact K.map_comp f g

/-- Every original finite interval and both endpoints preserve the actual model square. -/
theorem productTotalEIntTailModelIso_coefficient {j k : Jᵒᵖ} (f : j ⟶ k) :
    ResolutionProductTailComplexMorphism.diagramHom (A.map f.unop) ≫
        (productTotalEIntTailModelIso (M k) (hM k)).hom =
      (productTotalEIntTailModelIso (M j) (hM j)).hom ≫
        productTotalNativeEIntCoefficientHom A hnegA f := by
  apply NatTrans.ext
  funext i
  induction i using WithBotTop.rec with
  | bot => change (𝟙 (0 : CochainComplex C ℤ)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; rfl
  | coe i =>
      change dualResolutionTailHom (A.map f.unop) (-i) ≫ (eM k (-i)).hom =
        (eM j (-i)).hom ≫ productTotalNativeTailCoefficientHom A hnegA f (-i)
      exact productTotalTailModelIso_coefficient A hnegA f (-i)
  | top =>
      change oppositeTotalMap (A.map f.unop) ≫ 𝟙 _ = 𝟙 _ ≫ K.map f
      simp only [productTotalModelCoefficientMap_eq_original, Category.comp_id, Category.id_comp]

end HomologicalComplex₂
