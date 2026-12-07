/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Homotopy
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesConstruction

/-!
# The column homotopies of a mixed homotopy

Column p has differential (-1)^p b, so its homotopy has the same constant
sign. Native zero extension supplies every component, including the unsupported
cells. The two adjacent column homotopies commute with the horizontal mixed
map precisely because the original homotopy anticommutes with B.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {K L : ChainComplex C ℕ} {f g : K ⟶ L}

/-- Native extension transports a general chain homotopy to the signed column. -/
@[implicit_reducible]
def mixedColumnMapHomotopy (h : _root_.Homotopy f g) (p : ℕ) :
    _root_.Homotopy (mixedColumnMap f p) (mixedColumnMap g p) where
  hom q q' := ((-1 : ℤˣ) ^ p) •
    (h.extend (ComplexShape.embeddingDown'Add (1 : ℕ) p)).hom q q'
  zero q q' hqq := by
    rw [(h.extend (ComplexShape.embeddingDown'Add (1 : ℕ) p)).zero q q' hqq,
      smul_zero]
  comm q := by
    let E : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℕ) :=
      ComplexShape.embeddingDown'Add (1 : ℕ) p
    let hE := h.extend E
    have hq := hE.comm q
    change (HomologicalComplex.extendMap f E).f q =
      (((-1 : ℤˣ) ^ p) • (K.extend E).d q ((ComplexShape.down ℕ).next q)) ≫
          (((-1 : ℤˣ) ^ p) • hE.hom ((ComplexShape.down ℕ).next q) q) +
        (((-1 : ℤˣ) ^ p) • hE.hom q ((ComplexShape.down ℕ).prev q)) ≫
          (((-1 : ℤˣ) ^ p) • (L.extend E).d ((ComplexShape.down ℕ).prev q) q) +
        (HomologicalComplex.extendMap g E).f q
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
      Int.units_mul_self, one_smul]
    exact hq

/-- The signed column component is the original extended component. -/
@[simp]
theorem mixedColumnMapHomotopy_hom (h : _root_.Homotopy f g) (p q q' : ℕ) :
    (mixedColumnMapHomotopy h p).hom q q' =
      ((-1 : ℤˣ) ^ p) •
        (h.extend (ComplexShape.embeddingDown'Add (1 : ℕ) p)).hom q q' :=
  rfl

/-- In supported coordinates the column homotopy is (-1)^p times the original
homotopy, with both native coordinate isomorphisms retained. -/
theorem mixedColumnMapHomotopy_coordinates (h : _root_.Homotopy f g)
    (p n n' q q' : ℕ) (hn : n + p = q) (hn' : n' + p = q') :
    (mixedColumnMapHomotopy h p).hom q q' =
      (mixedColumnIso K p n q hn).hom ≫
        (((-1 : ℤˣ) ^ p) • h.hom n n') ≫ (mixedColumnIso L p n' q' hn').inv := by
  rw [mixedColumnMapHomotopy_hom,
    _root_.Homotopy.extend_hom_eq h (ComplexShape.embeddingDown'Add (1 : ℕ) p)
      hn hn']
  simp only [mixedColumnIso, Linear.units_smul_comp, Linear.comp_units_smul,
    Category.assoc]

end ChainComplex

namespace MixedComplex.Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {M N : MixedComplex C} {f g : M ⟶ N} (h : MixedComplex.Homotopy f g)

/-- The two signed column homotopies form the horizontal commutation square.
The unsupported source cell is the actual zero-extension object. -/
theorem column_horizontal_comm (p q : ℕ) :
    (ChainComplex.mixedColumnMapHomotopy h.underlying (p + 1)).hom q (q + 1) ≫
        (ChainComplex.mixedHorizontalMap N.underlying N.boundaryHomotopy p).f (q + 1) =
      (ChainComplex.mixedHorizontalMap M.underlying M.boundaryHomotopy p).f q ≫
        (ChainComplex.mixedColumnMapHomotopy h.underlying p).hom q (q + 1) := by
  by_cases hpq : p + 1 ≤ q
  · let n := q - (p + 1)
    have hn : n + (p + 1) = q := Nat.sub_add_cancel hpq
    let eM := ChainComplex.mixedColumnIso M.underlying (p + 1) n q hn
    let eN := ChainComplex.mixedColumnIso N.underlying p (n + 2) (q + 1) (by omega)
    apply (cancel_epi eM.inv).1
    apply (cancel_mono eN.hom).1
    rw [ChainComplex.mixedHorizontalMap_f, ChainComplex.mixedHorizontalMap_f,
      ChainComplex.mixedHorizontalComponent_eq N.underlying N.boundaryHomotopy
        p (n + 1) (q + 1) (by omega),
      ChainComplex.mixedHorizontalComponent_eq M.underlying M.boundaryHomotopy
        p n q hn,
      ChainComplex.mixedColumnMapHomotopy_coordinates h.underlying
        (p + 1) n (n + 1) q (q + 1) hn (by omega),
      ChainComplex.mixedColumnMapHomotopy_coordinates h.underlying
        p (n + 1) (n + 2) q (q + 1) (by omega) (by omega)]
    dsimp only [eM, eN]
    simp only [MixedComplex.boundaryHomotopy_hom, Category.assoc,
      Linear.units_smul_comp, Linear.comp_units_smul,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Iso.hom_inv_id,
      Category.id_comp, Category.comp_id]
    have hsign : ((-1 : ℤˣ) ^ (p + 1)) = -((-1 : ℤˣ) ^ p) := by
      apply Units.ext
      change ((-1 : ℤ) ^ (p + 1)) = -((-1 : ℤ) ^ p)
      rw [pow_succ, mul_neg_one]
    have hB : M.B n ≫ h.underlying.hom (n + 1) (n + 2) =
        -(h.underlying.hom n (n + 1) ≫ N.B (n + 1)) :=
      eq_neg_of_add_eq_zero_right (h.anticomm n)
    rw [hsign, Units.neg_smul, hB, smul_neg]
  · exact (ChainComplex.mixedColumn_isZero M.underlying (p + 1) q
      (by omega)).eq_of_src _ _

end MixedComplex.Homotopy
