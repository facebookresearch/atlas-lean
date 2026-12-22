/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalTailSpectralObject
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Original horizontal-column readers of adjacent product-total bands

The adjacent band has exactly the original resolution index p. Its
differential is the original horizontal-column differential, since all
earlier entries lie below p. The native column shift by -p changes that
differential by its integer sign. The original phase p times (n-p) gives
the actual chain isomorphism with the shifted native horizontal column.

The native homology shift comparison then reads the identity-ended E
column in total degree p+q as degree-q homology of the original column.
All first and total degrees are integers; no column-support bound is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe uC vC

namespace HomologicalComplex₂

/-- The unique original resolution index in the adjacent finite band. -/
def productTotalAdjacentBandIndex (p : ℕ) : Pi.finiteBandIndex p (p + 1) :=
  ⟨⟨p, Nat.lt_succ_self p⟩, le_refl p⟩

/-- An adjacent original band has exactly its one resolution index. -/
instance productTotalAdjacentBandIndex_unique (p : ℕ) :
    Unique (Pi.finiteBandIndex p (p + 1)) where
  default := productTotalAdjacentBandIndex p
  uniq n := by
    apply Subtype.ext
    apply Fin.ext
    have hlo : p ≤ n.1.val := n.2
    have hhi : n.1.val < p + 1 := n.1.isLt
    change n.1.val = p
    omega

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local instance productTotalColumnFamily_hasProduct (n : ℤ) :
    HasProduct (productTotalNatFamily M n) :=
  productTotalNatHasProduct M hneg n

/-- The original native horizontal column at resolution degree p, after unop. -/
def productTotalOriginalColumn (p : ℕ) : CochainComplex C ℤ :=
  (M.flip.X (p : ℤ)).unop

/-- The unscaled adjacent-band product chart and the native column degree shift. -/
def productTotalBandColumnComponentIso (p : ℕ) (n : ℤ) :
    (productTotalNativeBand M hneg p (p + 1)).X n ≅
      ((productTotalOriginalColumn M p)⟦-(p : ℤ)⟧).X n :=
  productUniqueIso (fun k : Pi.finiteBandIndex p (p + 1) => productTotalNatFamily M n k.1.val) ≪≫
    (CochainComplex.shiftFunctorObjXIso (productTotalOriginalColumn M p)
      (-(p : ℤ)) n (n - (p : ℤ)) (by omega)).symm

/-- The adjacent band retains exactly the original horizontal-column differential. -/
theorem productTotalNativeBand_d_column (p : ℕ) (n : ℤ) :
    (productTotalNativeBand M hneg p (p + 1)).d n (n + 1) ≫
        Pi.π (fun k : Pi.finiteBandIndex p (p + 1) =>
          productTotalNatFamily M (n + 1) k.1.val) (productTotalAdjacentBandIndex p) =
      Pi.π (fun k : Pi.finiteBandIndex p (p + 1) =>
          productTotalNatFamily M n k.1.val) (productTotalAdjacentBandIndex p) ≫
        (productTotalOriginalColumn M p).d (n - (p : ℤ)) (n + 1 - (p : ℤ)) := by
  have hk (k : Fin p) : ¬ p ≤ k.val := not_le_of_gt k.isLt
  have h := HomologicalComplex.countableProductBand_d_π
    ((M.total (.down ℤ)).unop) (productTotalNatFamily M) (productTotalNatTermIso M hneg)
    (productTotalNatDiagonal M) (productTotalNatEarlier M)
    (productTotalNatDifferential_rows M hneg) p (p + 1) n (n + 1)
    (productTotalAdjacentBandIndex p)
  simpa [productTotalNativeBand, productTotalNatDiagonal, productTotalNatHorizontal,
    productTotalOriginalColumn, HomologicalComplex.unop, HomologicalComplex₂.flip,
    productTotalAdjacentBandIndex, hk] using h

private theorem productTotalBandColumnComponentIso_comm
    (p : ℕ) (i j : ℤ) (hij : i + 1 = j) :
    (productTotalBandColumnComponentIso M hneg p i).hom ≫
        ((productTotalOriginalColumn M p)⟦-(p : ℤ)⟧).d i j =
      (-(p : ℤ)).negOnePow •
        ((productTotalNativeBand M hneg p (p + 1)).d i j ≫
          (productTotalBandColumnComponentIso M hneg p j).hom) := by
  subst j
  have h := productTotalNativeBand_d_column M hneg p i
  simp only [productTotalBandColumnComponentIso, Iso.trans_hom, Iso.symm_hom,
    productUniqueIso_hom, CochainComplex.shiftFunctorObjXIso, sub_eq_add_neg,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv, Category.comp_id,
    CochainComplex.shiftFunctor_obj_d']
  rw [Linear.comp_units_smul]
  exact congrArg (fun f => (-(p : ℤ)).negOnePow • f)
    (by simpa only [sub_eq_add_neg] using h.symm)

private theorem productTotalColumnPhase_step (p : ℕ) (i j : ℤ) (hij : i + 1 = j) :
    ((p : ℤ) * (i - (p : ℤ))).negOnePow * (-(p : ℤ)).negOnePow =
      ((p : ℤ) * (j - (p : ℤ))).negOnePow := by
  rw [Int.negOnePow_neg, ← Int.negOnePow_add]
  congr 1
  rw [← hij]
  ring

/-- The original integer phase corrects the native column-shift differential sign. -/
def productTotalBandColumnPhaseComponentIso (p : ℕ) (n : ℤ) :
    (productTotalNativeBand M hneg p (p + 1)).X n ≅
      ((productTotalOriginalColumn M p)⟦-(p : ℤ)⟧).X n where
  hom := ((p : ℤ) * (n - (p : ℤ))).negOnePow •
    (productTotalBandColumnComponentIso M hneg p n).hom
  inv := ((p : ℤ) * (n - (p : ℤ))).negOnePow •
    (productTotalBandColumnComponentIso M hneg p n).inv
  hom_inv_id := by
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
      Int.units_mul_self, one_smul, Iso.hom_inv_id]
  inv_hom_id := by
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
      Int.units_mul_self, one_smul, Iso.inv_hom_id]

/-- The computed adjacent band is the actual shifted native horizontal column. -/
def productTotalNativeBandColumnShiftIso (p : ℕ) :
    productTotalNativeBand M hneg p (p + 1) ≅
      (productTotalOriginalColumn M p)⟦-(p : ℤ)⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => productTotalBandColumnPhaseComponentIso M hneg p n)
    (fun i j hij => by
      have hrel : i + 1 = j := hij
      change (((p : ℤ) * (i - (p : ℤ))).negOnePow •
          (productTotalBandColumnComponentIso M hneg p i).hom) ≫
          ((productTotalOriginalColumn M p)⟦-(p : ℤ)⟧).d i j =
        (productTotalNativeBand M hneg p (p + 1)).d i j ≫
          (((p : ℤ) * (j - (p : ℤ))).negOnePow •
            (productTotalBandColumnComponentIso M hneg p j).hom)
      rw [Linear.units_smul_comp,
        productTotalBandColumnComponentIso_comm M hneg p i j hrel,
        smul_smul, productTotalColumnPhase_step p i j hrel, Linear.comp_units_smul])

/-- Every chain-reader component has the original phase p times its first degree. -/
@[simp]
theorem productTotalNativeBandColumnShiftIso_hom_f (p : ℕ) (n : ℤ) :
    (productTotalNativeBandColumnShiftIso M hneg p).hom.f n =
      ((p : ℤ) * (n - (p : ℤ))).negOnePow •
        (productTotalBandColumnComponentIso M hneg p n).hom := rfl

/-- In total degree p+q the original component phase is exactly p times q. -/
theorem productTotalNativeBandColumnShiftIso_hom_f_totalDegree (p : ℕ) (q : ℤ) :
    (productTotalNativeBandColumnShiftIso M hneg p).hom.f ((p : ℤ) + q) =
      ((p : ℤ) * q).negOnePow •
        (productTotalBandColumnComponentIso M hneg p ((p : ℤ) + q)).hom := by
  simp only [productTotalNativeBandColumnShiftIso_hom_f, add_sub_cancel_left]

/-- The native E-column in total degree p+q reads degree-q homology of the original column. -/
def productTotalNativeE1ColumnOriginalRowIso (p : ℕ) (q : ℤ) :
    productTotalNativeE1Column M hneg p ((p : ℤ) + q) ≅
      (productTotalOriginalColumn M p).homology q :=
  productTotalNativeE1ColumnBandIso M hneg p ((p : ℤ) + q) ≪≫
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) ((p : ℤ) + q)).mapIso
      (productTotalNativeBandColumnShiftIso M hneg p) ≪≫
    (CochainComplex.ShiftSequence.shiftIso C (-(p : ℤ)) ((p : ℤ) + q) q (by omega)).app
      (productTotalOriginalColumn M p)

/-- The original row reader is the same native E, actual chain and homology-shift composite. -/
@[simp]
theorem productTotalNativeE1ColumnOriginalRowIso_hom (p : ℕ) (q : ℤ) :
    (productTotalNativeE1ColumnOriginalRowIso M hneg p q).hom =
      (productTotalNativeE1ColumnBandIso M hneg p ((p : ℤ) + q)).hom ≫
        HomologicalComplex.homologyMap (productTotalNativeBandColumnShiftIso M hneg p).hom
          ((p : ℤ) + q) ≫
        ((CochainComplex.ShiftSequence.shiftIso C (-(p : ℤ))
          ((p : ℤ) + q) q (by omega)).app (productTotalOriginalColumn M p)).hom := by
  simp only [productTotalNativeE1ColumnOriginalRowIso, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc]

end HomologicalComplex₂

