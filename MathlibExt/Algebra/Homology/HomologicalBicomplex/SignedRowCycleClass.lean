/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalSignedRowHomology
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public meta import Lean.Elab.Tactic.Omega

/-!
# Native cycle classes in signed total rows

The signed-row and extension comparisons identify a row cycle with a
class in total degree. Cancelling the native factor `ε(p)^q` gives
coordinates that retain the original cycle morphism. These are the
coordinates used by the canonical homology tensorator.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  (p q n : ℕ) (h : p + q = n) {A : C}
  (x : A ⟶ (B.X p).X q) (hx : x ≫ (B.X p).d q ((ComplexShape.down ℕ).next q) = 0)

/-- The native cycle lift in the signed row, with its actual sign in the cycle equation. -/
def signedRowCycleLift : A ⟶ (B.signedRow p).cycles q :=
  (B.signedRow p).liftCycles x ((ComplexShape.down ℕ).next q) rfl (by
    change x ≫ ((ComplexShape.down ℕ).ε p • (B.X p).d q
      ((ComplexShape.down ℕ).next q)) = 0
    rw [Linear.comp_units_smul, hx, smul_zero])

/-- Extend the actual row cycle into its native total-degree cycles object. -/
def totalRowCycleLift : A ⟶ (B.totalRow p).cycles n :=
  signedRowCycleLift B p q x hx ≫
    ((B.signedRow p).extendCyclesIso (ComplexShape.embeddingDown'Add 1 p)
      (by change q + p = n; omega)).inv

/-- The native homology class of that same cycle in total degree. -/
def totalRowCycleClass : A ⟶ (B.totalRow p).homology n :=
  signedRowCycleLift B p q x hx ≫ (B.signedRow p).homologyπ q ≫
    ((B.signedRow p).extendHomologyIso (ComplexShape.embeddingDown'Add 1 p)
      (by change q + p = n; omega)).inv

/-- The extended cycle lift retains its literal row-coordinate morphism. -/
@[reassoc]
theorem totalRowCycleLift_iCycles :
    totalRowCycleLift B p q n h x hx ≫ (B.totalRow p).iCycles n =
      x ≫ (B.totalRowXIso p q n h).inv := by
  simp only [totalRowCycleLift, Category.assoc,
    HomologicalComplex.extendCyclesIso_inv_iCycles]
  change signedRowCycleLift B p q x hx ≫
    (B.signedRow p).iCycles q ≫ (B.totalRowXIso p q n h).inv = _
  simp only [signedRowCycleLift, HomologicalComplex.liftCycles_i_assoc]

/-- The total row class is the original native cycles-to-homology projection. -/
theorem totalRowCycleClass_eq :
    totalRowCycleClass B p q n h x hx =
      totalRowCycleLift B p q n h x hx ≫ (B.totalRow p).homologyπ n := by
  simp only [totalRowCycleClass, totalRowCycleLift, Category.assoc,
    HomologicalComplex.homologyπ_extendHomologyIso_inv]

/-- Remove the native signed-row normalization from the actual homology coordinate. -/
def normalizedTotalRowHomologyIso :
    (B.totalRow p).homology n ≅ (B.X p).homology q :=
  B.totalRowHomologyIsoAt p q n h ≪≫
    ((((ComplexShape.down ℕ).ε p) ^ q)⁻¹ • Iso.refl _)

/-- The normalized coordinate carries the actual row class to the original cycle class. -/
@[reassoc]
theorem totalRowCycleClass_normalizedHomologyIso :
    totalRowCycleClass B p q n h x hx ≫
        (normalizedTotalRowHomologyIso B p q n h).hom =
      (B.X p).liftCycles x ((ComplexShape.down ℕ).next q) rfl hx ≫
        (B.X p).homologyπ q := by
  let S := B.signedRow p
  let a := ((ComplexShape.down ℕ).ε p) ^ q
  let z := signedRowCycleLift B p q x hx
  let w := (B.X p).liftCycles x ((ComplexShape.down ℕ).next q) rfl hx
  have hz : z ≫ HomologicalComplex.cyclesMap (B.signedRowIso p).hom q = a • w := by
    apply (cancel_mono ((B.X p).iCycles q)).mp
    simp only [z, w, a, signedRowCycleLift, Category.assoc,
      HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
      signedRowIso_hom_f, Linear.comp_units_smul, Linear.units_smul_comp,
      Category.comp_id, HomologicalComplex.liftCycles_i]
  change z ≫ S.homologyπ q ≫
      (S.extendHomologyIso (ComplexShape.embeddingDown'Add 1 p)
        (by change q + p = n; omega)).inv ≫
      ((S.extendHomologyIso (ComplexShape.embeddingDown'Add 1 p)
        (by change q + p = n; omega)).hom ≫
        HomologicalComplex.homologyMap (B.signedRowIso p).hom q ≫ a⁻¹ • 𝟙 _) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [S.homologyπ_naturality]
  rw [← Category.assoc, hz]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.comp_id,
    inv_smul_smul, smul_inv_smul]

end HomologicalComplex₂
