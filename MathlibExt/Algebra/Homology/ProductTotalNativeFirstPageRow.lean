/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalNativeIntegerPages
public import MathlibExt.Algebra.Homology.VerticalHomologyComplex
public import MathlibExt.Algebra.Homology.Embedding.NonnegativeIntNatCohomology
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.Opposite
import Mathlib.Tactic

/-! # The original integer row of the native first page -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows HomologicalComplex
open CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex₂

/-- Fixing the second integer coordinate embeds the cochain shape into the first-page shape. -/
def productTotalFirstPageRowEmbedding (q : ℤ) :
    (ComplexShape.up ℤ).Embedding (ComplexShape.up' (⟨1, 0⟩ : ℤ × ℤ)) :=
  ComplexShape.Embedding.mk' _ _ (fun p => (p, q))
    (fun _ _ h => congrArg Prod.fst h)
    (by
      intro i j
      change (i + 1 = j) ↔ ((i, q) + (1, 0) = (j, q))
      constructor
      · intro h
        subst j
        simp
      · intro h
        simpa using congrArg Prod.fst h)

instance (q : ℤ) : (productTotalFirstPageRowEmbedding q).IsRelIff := by
  dsimp [productTotalFirstPageRowEmbedding]
  infer_instance

variable {C : Type*} [Category* C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "X" => productTotalNativeSpectralObject M hneg
local notation "D" => integerStagePageCore productTotalIntegerTailStage
local notation "S" => productTotalNativeIntegerSpectralSequence M hneg

/-- The original full integer row of the actual native first page. -/
def productTotalNativeFirstPageRow (q : ℤ) : CochainComplex C ℤ :=
  (S.page 1).restriction (productTotalFirstPageRowEmbedding q)

/-- Row homology is the actual native second-page object at the same position. -/
def productTotalNativeFirstPageRowSecondPageIso (p q : ℤ) :
    (productTotalNativeFirstPageRow M hneg q).homology p ≅ (S.page 2).X (p, q) :=
  (S.page 1).restrictionHomologyIso (productTotalFirstPageRowEmbedding q)
      (p - 1) p (p + 1)
      ((ComplexShape.up ℤ).prev_eq' (by change p - 1 + 1 = p; omega))
      ((ComplexShape.up ℤ).next_eq' (by rfl))
      (i' := (p - 1, q)) (j' := (p, q)) (k' := (p + 1, q)) rfl rfl rfl
      ((ComplexShape.up' (⟨1, 0⟩ : ℤ × ℤ)).prev_eq' (by
        change (p - 1, q) + (1, 0) = (p, q)
        ext <;> simp))
      ((ComplexShape.up' (⟨1, 0⟩ : ℤ × ℤ)).next_eq' (by
        change (p, q) + (1, 0) = (p + 1, q)
        ext <;> simp)) ≪≫
    S.iso 1 2 (p, q) rfl (by omega)

/-- The original interval arrow attached to an arbitrary integer resolution index. -/
def productTotalIntegerAdjacentArrow (p : ℤ) :
    ((p + 1) : OrderDual ℤ) ⟶ (p : OrderDual ℤ) :=
  homOfLE (show p ≤ p + 1 by omega)

/-- Every integer first-page position reads its original finite-band quotient. -/
def productTotalNativeFirstPageIntegerBandIso (p q : ℤ) :
    (S.page 1).X (p, q) ≅
      (productTotalNativeBand M hneg p.toNat (p + 1).toNat).homology (p + q) :=
  X.spectralSequenceFirstPageXIso D (p, q) ((p + 1) : OrderDual ℤ) (p : OrderDual ℤ)
      (by dsimp [integerStagePageCore, productTotalIntegerTailStage]; omega)
      (by dsimp [integerStagePageCore, productTotalIntegerTailStage]; omega)
      (p + q) rfl ≪≫
    productTotalTailIntervalHomologyIso M hneg (p + q) (mk₁ (productTotalIntegerAdjacentArrow p))

/-- A zero-width original band is the zero cochain complex. -/
theorem productTotalNativeBand_zero_width : IsZero (productTotalNativeBand M hneg 0 0) := by
  rw [IsZero.iff_id_eq_zero]
  ext n
  apply Pi.hom_ext
  intro r
  exact Fin.elim0 r.1

/-- A negative resolution index on the actual native first page is zero. -/
theorem productTotalNativeFirstPage_negative (p q : ℤ) (hp : p < 0) :
    IsZero ((S.page 1).X (p, q)) := by
  have h₀ : p.toNat = 0 := Int.toNat_of_nonpos (by omega)
  have h₁ : (p + 1).toNat = 0 := Int.toNat_of_nonpos (by omega)
  have hz : 𝟙 (productTotalNativeBand M hneg 0 0) = 0 :=
    (IsZero.iff_id_eq_zero _).1 (productTotalNativeBand_zero_width M hneg)
  have hh : IsZero ((productTotalNativeBand M hneg 0 0).homology (p + q)) := by
    rw [IsZero.iff_id_eq_zero]
    simpa using congrArg (fun f => (homologyFunctor C (.up ℤ) (p + q)).map f) hz
  apply hh.of_iso
  simpa only [h₀, h₁] using productTotalNativeFirstPageIntegerBandIso M hneg p q

/-- The original integer first-page row has zero terms in negative resolution degrees. -/
theorem productTotalNativeFirstPageRow_negative (p q : ℤ) (hp : p < 0) :
    IsZero ((productTotalNativeFirstPageRow M hneg q).X p) :=
  productTotalNativeFirstPage_negative M hneg p q hp

/-- The original resolution-direction homology row, after unop. -/
def productTotalOriginalColumnHomologyRow (q : ℤ) : CochainComplex C ℤ :=
  (M.flip.verticalHomologyComplexOfShapes q).unop

/-- The original homology row also vanishes in negative resolution degrees. -/
theorem productTotalOriginalColumnHomologyRow_negative (p q : ℤ) (hp : p < 0) :
    IsZero ((productTotalOriginalColumnHomologyRow M q).X p) := by
  have hz : IsZero (M.flip.X p) := by
    rw [IsZero.iff_id_eq_zero]
    ext i
    exact (hneg i p hp).eq_zero_of_src _
  have hi : 𝟙 (M.flip.X p) = 0 := (IsZero.iff_id_eq_zero _).1 hz
  have hh := congrArg (fun f => (homologyFunctor Cᵒᵖ (.down ℤ) q).map f) hi
  rw [IsZero.iff_id_eq_zero]
  simpa [productTotalOriginalColumnHomologyRow] using congrArg Quiver.Hom.unop hh

private theorem originalRow_homologyUnop_naturality
    {K L : ChainComplex Cᵒᵖ ℤ} (f : K ⟶ L) (q : ℤ) :
    homologyMap ((HomologicalComplex.unopFunctor C (.down ℤ)).map f.op) q ≫
        (homologyUnop K q).hom =
      (homologyUnop L q).hom ≫ (homologyMap f q).unop := by
  let g := (HomologicalComplex.unopFunctor C (.down ℤ)).map f.op
  have h := homologyOp_hom_naturality g q
  simpa [g, homologyUnop] using (congrArg Quiver.Hom.unop h).symm

/-- The original first-page row terms read the original column homology, including the
zero negative-resolution terms. -/
def productTotalNativeFirstPageRowOriginalTermIso (p q : ℤ) :
    (productTotalNativeFirstPageRow M hneg q).X p ≅
      (productTotalOriginalColumnHomologyRow M q).X p := by
  cases p with
  | ofNat p =>
      exact productTotalNativeFirstPageOriginalRowIso M hneg p q ≪≫
        homologyUnop (M.flip.X (p : ℤ)) q
  | negSucc p =>
      exact (productTotalNativeFirstPageRow_negative M hneg (Int.negSucc p) q (by omega)).iso
        (productTotalOriginalColumnHomologyRow_negative M hneg (Int.negSucc p) q (by omega))

/-- The actual native first-page row is the original resolution-direction homology complex. -/
def productTotalNativeFirstPageRowOriginalIso (q : ℤ) :
    productTotalNativeFirstPageRow M hneg q ≅ productTotalOriginalColumnHomologyRow M q :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => productTotalNativeFirstPageRowOriginalTermIso M hneg p q)
    (by
      intro i j hij
      change i + 1 = j at hij
      subst j
      cases i with
      | ofNat p =>
          have hf := productTotalNativeFirstPage_d_originalRow M hneg p q
          have hn := originalRow_homologyUnop_naturality
            (M.flip.d ((p + 1 : ℕ) : ℤ) (p : ℤ)) q
          simp only [productTotalNativeFirstPageRowOriginalTermIso,
            productTotalOriginalColumnHomologyRow, verticalHomologyComplexOfShapes_d,
            HomologicalComplex.unop_d, Iso.trans_hom, productTotalNativeFirstPageRow,
            productTotalFirstPageRowEmbedding, HomologicalComplex.restriction_d, Category.assoc]
          rw [← hn, ← reassoc_of% hf]
      | negSucc p =>
          exact (productTotalNativeFirstPageRow_negative M hneg (Int.negSucc p) q
            (by omega)).eq_of_src _ _)

/-- Homology of the actual native first-page row is the second page, through the original
resolution-direction homology complex. -/
def productTotalNativeSecondPageOriginalRowHomologyIso (p q : ℤ) :
    (S.page 2).X (p, q) ≅ (productTotalOriginalColumnHomologyRow M q).homology p :=
  (productTotalNativeFirstPageRowSecondPageIso M hneg p q).symm ≪≫
    (homologyFunctor C (.up ℤ) p).mapIso (productTotalNativeFirstPageRowOriginalIso M hneg q)

/-- In every nonnegative resolution degree, the actual second page is the homology
of the original natural resolution row. The support is derived from `hneg`. -/
def productTotalNativeSecondPageOriginalNatRowHomologyIso (p : ℕ) (q : ℤ) :
    (S.page 2).X ((p : ℤ), q) ≅
      ((productTotalOriginalColumnHomologyRow M q).restriction
        ComplexShape.embeddingUpNat).homology p := by
  letI : (productTotalOriginalColumnHomologyRow M q).IsStrictlySupported
      ComplexShape.embeddingUpNat :=
    isStrictlySupported_embeddingUpNat_of_negative_zero (productTotalOriginalColumnHomologyRow M q)
      (fun i hi => productTotalOriginalColumnHomologyRow_negative M hneg i q hi)
  exact productTotalNativeSecondPageOriginalRowHomologyIso M hneg (p : ℤ) q ≪≫
    (productTotalOriginalColumnHomologyRow M q).nonnegativeIntNatHomologyIso p

/-- The actual second page vanishes in negative resolution degrees. -/
theorem productTotalNativeSecondPage_negative (p q : ℤ) (hp : p < 0) :
    IsZero ((S.page 2).X (p, q)) := by
  have hz : IsZero ((productTotalOriginalColumnHomologyRow M q).homology p) :=
    ShortComplex.isZero_homology_of_isZero_X₂
      ((productTotalOriginalColumnHomologyRow M q).sc p)
      (productTotalOriginalColumnHomologyRow_negative M hneg p q hp)
  exact hz.of_iso (productTotalNativeSecondPageOriginalRowHomologyIso M hneg p q)

end HomologicalComplex₂
