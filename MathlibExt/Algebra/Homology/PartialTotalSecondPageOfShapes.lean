/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalRowHomologyCoordinates
public import MathlibExt.Algebra.Homology.PartialTotalFirstPageDifferential
public import MathlibExt.Algebra.Homology.VerticalHomologyComplex
public import MathlibExt.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.Embedding.Boundary

/-!
# The second page of the canonical partial-total sequence

The existing actual first-page row comparison is combined with the native
signed-row homology comparison. Its signed-row factor is removed by the
inverse unit `ε(p)^q`. The actual first-page differential then becomes the
original horizontal homology map in Main's shape-generic vertical-homology
complex. Restriction to a row and native successor homology give the second
page comparison without a supplied first-page square or homology isomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

local notation "E" => B.partialTotalSpectralObject.spectralSequence
  CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- The existing first-page row coordinates, followed by signed-row homology,
identify the first-page object with the original row homology. The inverse
actual signed-row factor removes the coordinate phase. -/
noncomputable def partialTotalFirstPageVerticalHomologyIso (p q : ℕ) :
    (E.page 1).X (p, q) ≅ (B.X p).homology q :=
  ((((ComplexShape.down ℕ).ε p) ^ q)⁻¹ • Iso.refl _) ≪≫
    B.partialTotalSpectralSequenceFirstPageRowIso p q ≪≫ B.totalRowHomologyIso p q

/-- Forward map of the actual normalized first-page comparison. -/
theorem partialTotalFirstPageVerticalHomologyIso_hom (p q : ℕ) :
    (B.partialTotalFirstPageVerticalHomologyIso p q).hom =
      (((ComplexShape.down ℕ).ε p) ^ q)⁻¹ •
        ((B.partialTotalSpectralSequenceFirstPageRowIso p q).hom ≫
          (B.totalRowHomologyIso p q).hom) := by
  simp only [partialTotalFirstPageVerticalHomologyIso, Iso.trans_hom,
    Iso.refl_hom, Linear.units_smul_comp, Category.id_comp, Category.assoc]

/-- The actual first-page differential is the original horizontal homology
map in normalized signed-row coordinates. The equation follows from Main's
actual row differential law and the earned total-row transport square. -/
theorem partialTotalFirstPage_d_verticalHomology (p q : ℕ) :
    (E.page 1).d (p + 1, q) (p, q) ≫
        (B.partialTotalFirstPageVerticalHomologyIso p q).hom =
      (B.partialTotalFirstPageVerticalHomologyIso (p + 1) q).hom ≫
        HomologicalComplex.homologyMap (B.d (p + 1) p) q := by
  have hu : (((ComplexShape.down ℕ).ε p) ^ q)⁻¹ *
      (((ComplexShape.down ℕ).ε p) ^ q *
        (((ComplexShape.down ℕ).ε (p + 1)) ^ q)⁻¹) =
      (((ComplexShape.down ℕ).ε (p + 1)) ^ q)⁻¹ := by
    rw [← mul_assoc, inv_mul_cancel, one_mul]
  rw [B.partialTotalFirstPageVerticalHomologyIso_hom,
    B.partialTotalFirstPageVerticalHomologyIso_hom,
    B.partialTotalSpectralSequenceFirstPage_d_eq_horizontalRowHomology p q]
  simp only [Category.assoc, Linear.comp_units_smul, Linear.units_smul_comp,
    Iso.inv_hom_id_assoc]
  rw [B.partialTotalHorizontalRowHomology_comp_totalRowHomologyIso_hom]
  simp only [Category.assoc, Linear.comp_units_smul, Linear.units_smul_comp,
    smul_smul, hu]

/-- The fixed vertical row embeds in the native first-page shape. -/
noncomputable def partialTotalFirstPageRowEmbedding (q : ℕ) :
    ComplexShape.Embedding (ComplexShape.down ℕ)
      (ComplexShape.spectralSequenceNat ⟨-(1 : ℤ), (1 : ℤ) - 1⟩) :=
  ComplexShape.Embedding.mk' _ _ (fun p => (p, q))
    (fun _ _ h => congrArg Prod.fst h)
    (by
      intro i j
      simp only [ComplexShape.down, ComplexShape.down',
        ComplexShape.spectralSequenceNat_rel_iff]
      constructor
      · intro h
        constructor <;> push_cast <;> omega
      · rintro ⟨h, _⟩
        omega)

noncomputable instance partialTotalFirstPageRowEmbedding_isRelIff (q : ℕ) :
    (partialTotalFirstPageRowEmbedding q).IsRelIff := by
  unfold partialTotalFirstPageRowEmbedding
  infer_instance

noncomputable instance partialTotalFirstPageRowEmbedding_isTruncGE (q : ℕ) :
    (partialTotalFirstPageRowEmbedding q).IsTruncGE where
  toIsRelIff := inferInstance
  mem_next {j k'} h := by
    refine ⟨k'.1, ?_⟩
    change (k'.1, q) = k'
    ext
    · rfl
    · have h₂ : (q : ℤ) = (k'.2 : ℤ) := by
        simpa [partialTotalFirstPageRowEmbedding] using h.2
      exact_mod_cast h₂

noncomputable instance partialTotalFirstPageRowEmbedding_isTruncLE (q : ℕ) :
    (partialTotalFirstPageRowEmbedding q).IsTruncLE where
  toIsRelIff := inferInstance
  mem_prev {i' j} h := by
    refine ⟨i'.1, ?_⟩
    change (i'.1, q) = i'
    ext
    · rfl
    · have h₂ : (i'.2 : ℤ) = (q : ℤ) := by
        simpa [partialTotalFirstPageRowEmbedding] using h.2
      exact_mod_cast h₂.symm

/-- The actual first-page row is the native restriction of the actual page. -/
noncomputable def partialTotalFirstPageRowComplex (q : ℕ) : ChainComplex C ℕ :=
  (E.page 1).restriction (partialTotalFirstPageRowEmbedding q)

/-- The actual first-page row is Main's shape-generic vertical homology
complex, by its component coordinates and the proved differential equation. -/
noncomputable def partialTotalFirstPageRowComplexIsoOfShapes (q : ℕ) :
    B.partialTotalFirstPageRowComplex q ≅ B.verticalHomologyComplexOfShapes q :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => B.partialTotalFirstPageVerticalHomologyIso p q) (by
      intro i j hij
      obtain rfl : i = j + 1 := hij.symm
      exact (B.partialTotalFirstPage_d_verticalHomology j q).symm)

/-- Native row restriction preserves the actual first-page homology at `(p,q)`. -/
noncomputable def partialTotalFirstPageRowHomologyIso (p q : ℕ) :
    (B.partialTotalFirstPageRowComplex q).homology p ≅ (E.page 1).homology (p, q) :=
  let e := partialTotalFirstPageRowEmbedding q
  (E.page 1).restrictionHomologyIsoAt e p (e.prev_f rfl) (e.next_f rfl)

/-- The actual second-page object is horizontal homology of Main's vertical
homology complex. The comparison is earned from the actual normalized row
and the native successor-page homology isomorphism. -/
noncomputable def partialTotalSecondPageVerticalHorizontalHomologyIso
    (p q : ℕ) : (E.page 2).X (p, q) ≅
      (B.verticalHomologyComplexOfShapes q).homology p :=
  (E.iso 1 2 (p, q)).symm ≪≫
    (B.partialTotalFirstPageRowHomologyIso p q).symm ≪≫
      HomologicalComplex.homologyMapIso (B.partialTotalFirstPageRowComplexIsoOfShapes q) p

end HomologicalComplex₂
