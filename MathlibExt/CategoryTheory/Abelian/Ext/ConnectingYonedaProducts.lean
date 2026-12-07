/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ContravariantConnectingNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.YonedaNaturalTransformations

/-!
# Signed connecting maps and homogeneous Yoneda actions

The standard contravariant connecting map in degree n is the left Yoneda
product with the extension class multiplied by (-1)^(n+1). Postcomposition
by a class of degree q therefore changes its compatibility square by
(-1)^q. The positive coefficient connecting map is the right Yoneda
product; comparing the two arrows at a shared short exact sequence retains
the degree-(q+1) sign of the contravariant arrow.

With a projective middle object, dimension shifting assembles into a natural
isomorphism of coefficient functors. Its forward and inverse readers respect
homogeneous coefficient actions with the same degree-q sign.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {S : ShortComplex C} (hS : S.ShortExact) {X Y Z : C}

private theorem connectingSign_product (p q : ℕ) :
    Int.negOnePow (p + q + 1 : ℕ) =
      Int.negOnePow (q : ℕ) * Int.negOnePow (p + 1 : ℕ) := by
  rw [show ((p + q + 1 : ℕ) : ℤ) = (q : ℤ) + ((p + 1 : ℕ) : ℤ) by omega,
    Int.negOnePow_add]

/-- A degree-q coefficient class contributes (-1)^q to the standard
contravariant connecting square, in every source degree. -/
theorem δ_comp_yoneda {p q : ℕ} (α : Ext S.X₁ Y p) (β : Ext Y Z q) :
    Ext.δ hS (p + q) (p + q + 1) rfl (α.comp β rfl) =
      Int.negOnePow (q : ℕ) •
        (Ext.δ hS p (p + 1) rfl α).comp β (show p + 1 + q = p + q + 1 by omega) := by
  have hc : hS.extClass.comp (α.comp β rfl) (Nat.add_comm 1 (p + q)) =
      (hS.extClass.comp α (Nat.add_comm 1 p)).comp β (by omega) :=
    (comp_assoc hS.extClass α β (Nat.add_comm 1 p) rfl (by omega)).symm
  simp only [Ext.δ_apply, Units.smul_def, smul_comp, smul_smul,
    hc, connectingSign_product, Units.val_mul]

/-- At an intermediate short exact sequence, the positive coefficient
connecting product and the standard contravariant product differ by the
standard degree-(q+1) sign. -/
theorem coefficientConnecting_pairing {p q : ℕ}
    (α : Ext X S.X₃ p) (β : Ext S.X₁ Y q) :
    α.comp (Ext.δ hS q (q + 1) rfl β) (show p + (q + 1) = p + q + 1 by omega) =
      Int.negOnePow (q + 1 : ℕ) •
        (α.comp hS.extClass rfl).comp β (show p + 1 + q = p + q + 1 by omega) := by
  have hc := comp_assoc α hS.extClass β rfl (Nat.add_comm 1 q) (by omega : p + 1 + q = p + q + 1)
  simpa only [Ext.δ_apply, Units.smul_def, comp_smul] using
    congrArg (fun x => Int.negOnePow (q + 1 : ℕ) • x) hc.symm

/-- The standard connecting arrows form a natural transformation of
coefficient-variable Ext functors. -/
def standardConnectingNatTrans (n : ℕ) :
    extFunctorObj S.X₁ n ⟶ extFunctorObj S.X₃ (n + 1) where
  app Y := AddCommGrpCat.ofHom (Ext.δ (Y := Y) hS n (n + 1) rfl)
  naturality {Y Y'} g := by
    apply AddCommGrpCat.ext
    intro α
    have h := δ_naturality hS hS (𝟙 S) g n α
    simpa only [ShortComplex.id_τ₁, ShortComplex.id_τ₃, mk₀_id_comp] using h

/-- The natural connecting transformation keeps the original standard
connecting map as its component on each coefficient. -/
@[simp]
theorem standardConnectingNatTrans_app (n : ℕ) (Y : C) (α : Ext S.X₁ Y n) :
    ((standardConnectingNatTrans hS n).app Y).hom α =
      Ext.δ hS n (n + 1) rfl α := rfl

/-- The natural connecting transformation is the signed homogeneous
source action of the extension class. -/
theorem standardConnectingNatTrans_eq_signed_yoneda (n : ℕ) :
    standardConnectingNatTrans hS n =
      Int.negOnePow (n + 1 : ℕ) • yonedaPrecomp hS.extClass (Nat.add_comm 1 n) := by
  apply NatTrans.ext
  intro Y
  apply AddCommGrpCat.ext
  intro α
  rfl

/-- Projectivity of the middle object makes positive-degree dimension
shifting a natural isomorphism in the coefficient object. -/
def standardDimensionShiftNaturalIso [Projective S.X₂] (n : ℕ) (hn : 0 < n) :
    extFunctorObj S.X₁ n ≅ extFunctorObj S.X₃ (n + 1) :=
  NatIso.ofComponents (fun Y => standardDimensionShiftIso hS Y n hn) (by
    intro Y Y' g
    have h := standardDimensionShiftIso_naturality hS hS (𝟙 S) g n hn
    simpa only [ShortComplex.id_τ₁, ShortComplex.id_τ₃, op_id, Functor.map_id,
      NatTrans.id_app, Category.id_comp] using h)

/-- The natural dimension-shift isomorphism has the standard connecting
transformation as its forward map. -/
@[simp]
theorem standardDimensionShiftNaturalIso_hom [Projective S.X₂] (n : ℕ) (hn : 0 < n) :
    (standardDimensionShiftNaturalIso hS n hn).hom = standardConnectingNatTrans hS n := by
  apply NatTrans.ext
  intro Y
  apply AddCommGrpCat.ext
  intro α
  rfl

/-- Homogeneous coefficient products commute with the forward dimension
shift up to their degree-q sign. -/
@[reassoc]
theorem standardDimensionShift_yoneda [Projective S.X₂] {p q : ℕ}
    (hp : 0 < p) (β : Ext Y Z q) :
    (yonedaPostcomp β (show p + q = p + q by rfl)).app (Opposite.op S.X₁) ≫
        (standardDimensionShiftIso hS Z (p + q) (by omega)).hom =
      Int.negOnePow (q : ℕ) •
        ((standardDimensionShiftIso hS Y p hp).hom ≫
          (yonedaPostcomp β (show p + 1 + q = p + q + 1 by omega)).app
            (Opposite.op S.X₃)) := by
  apply AddCommGrpCat.ext
  intro α
  exact δ_comp_yoneda hS α β

/-- The inverse dimension-shift reader respects homogeneous coefficient
products with the same degree-q sign. -/
@[reassoc]
theorem standardDimensionShift_inverse_yoneda [Projective S.X₂] {p q : ℕ}
    (hp : 0 < p) (β : Ext Y Z q) :
    (yonedaPostcomp β (show p + 1 + q = p + q + 1 by omega)).app
        (Opposite.op S.X₃) ≫ (standardDimensionShiftIso hS Z (p + q) (by omega)).inv =
      Int.negOnePow (q : ℕ) •
        ((standardDimensionShiftIso hS Y p hp).inv ≫
          (yonedaPostcomp β (show p + q = p + q by rfl)).app (Opposite.op S.X₁)) := by
  apply (cancel_epi (standardDimensionShiftIso hS Y p hp).hom).1
  have h := standardDimensionShift_yoneda hS hp β
  have hc := congrArg (fun f => Int.negOnePow (q : ℕ) •
    (f ≫ (standardDimensionShiftIso hS Z (p + q) (by omega)).inv)) h
  simpa only [Category.assoc, Linear.units_smul_comp, Linear.comp_units_smul,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, smul_smul,
    Int.units_mul_self, one_smul] using hc.symm

end CategoryTheory.Abelian.Ext
