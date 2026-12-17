/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedOriginalTotalPostnikovUnitImage
public import MathlibExt.CategoryTheory.Filtration.GradedPieceFunctor

/-!
# Original finite Postnikov grades and quotient readers

For the original bounded cochain $K=A^{\mathrm{unop}}$ and its computed mapped
product-total model, the transported finite Postnikov filtration retains every
step and transition. Applying the existing graded-piece functor identifies its
actual quotient grades with the native right-derived grades. The quotient reader
is the original native projection at the same finite cut.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC wC uD vD wD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [EnoughInjectives C] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive]
variable (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
  (bound : ℤ) (hbelow : ∀ p q : ℤ, p < bound → IsZero ((M.X p).X q))
  (A : ChainComplex Cᵒᵖ ℤ) (hA : ∀ i : ℤ, i < bound → IsZero (A.X i))
  (α : M.flip.X 0 ⟶ A) (w : M.flip.d 1 0 ≫ α = 0)

local notation "H" q =>
  ((homologyFunctor Cᵒᵖ (.down ℤ) q).mapHomologicalComplex (.down ℤ)).obj M.flip
local notation "B" q => (ComplexShape.embeddingDownNatToInt.restrictionFunctor Cᵒᵖ).obj (H q)

variable (R : ∀ q : ℤ, ProjectiveResolution (A.homology q))
  (hR : ∀ q : ℤ, (R q).complex = B q)
  (π : ∀ q : ℤ, B q ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (A.homology q))
  (hπ : ∀ q : ℤ, hR q ▸ (R q).π = π q)
  (hzero : ∀ q : ℤ, (π q).f 0 = homologyMap α q)
  (hI : ∀ p q : ℤ, Injective (unop ((M.X p).X q)))

local notation "K" => boundedOriginalProductTotalInputPlus bound A hA
local notation "JD" => boundedOriginalProductTotalPlus (mappedOriginalBicomplex F M)
  (mappedOriginalBicomplex_negative F M hneg) bound
  (mappedOriginalBicomplex_below F M bound hbelow)
local notation "hF" n => boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso
  F M hneg bound hbelow A hA α w R hR π hπ hzero hI n
local notation "uF" => boundedOriginalMappedProductTotalAugmentation
  F M hneg bound hbelow A hA α w
local notation "QC" => (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
local notation "PF" n a l => F.nativeRightDerivedFinitePostnikovFiltration (QC.obj K) n a l

local notation "TF" n a l => boundedOriginalTotalFinitePostnikovFiltration
  F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l
local notation "eF" n a l => boundedOriginalTotalFinitePostnikovIso
  F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l

/-- **Actual original-total finite grade.** Let $K=A^{\mathrm{unop}}$ with its
original bound and let $Q_CK$ be its actual derived input. For an ordered arrow
$f:i\to j$ in the finite cut window, take the existing graded quotient of the
transported image filtration on original mapped-total homology.

Source: derived here. -/
def boundedOriginalTotalFinitePostnikovGrade (n a : ℤ) (l : ℕ)
    {i j : Fin (l + 1)} (f : i ⟶ j) : D :=
  (FilteredObject.gradedPieceFunctor f).obj (TF n a l)

/-- **Computed comparison of the same quotient grades.** Under the original
support, recorded-resolution and injective-cell hypotheses, applying the native
grade functor to the computed filtered isomorphism identifies the original-total
grade with the right-derived Postnikov grade at the same arrow $f:i\to j$.

Source: derived here. -/
def boundedOriginalTotalFinitePostnikovGradeIso (n a : ℤ) (l : ℕ)
    {i j : Fin (l + 1)} (f : i ⟶ j) :
    boundedOriginalTotalFinitePostnikovGrade
      F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l f ≅
        (FilteredObject.gradedPieceFunctor f).obj (PF n a l) :=
  (FilteredObject.gradedPieceFunctor f).mapIso (eF n a l)

/-- **Original quotient reader in the native grade.** Read the grade of the
original-total filtration through its actual quotient projection followed by
the computed grade comparison. The source is the unchanged step at $j$.

Source: derived here. -/
def boundedOriginalTotalFinitePostnikovGradeReader (n a : ℤ) (l : ℕ)
    {i j : Fin (l + 1)} (f : i ⟶ j) :
    (TF n a l).filtration.obj j ⟶ (FilteredObject.gradedPieceFunctor f).obj (PF n a l) :=
  (FilteredObject.gradedPieceProjection f).app (TF n a l) ≫
    (boundedOriginalTotalFinitePostnikovGradeIso
      F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l f).hom

/-- **Unchanged native quotient projection.** The reader is exactly the original
right-derived finite Postnikov grade projection. Naturality of the existing
projection and identity maps on the retained step domains establish this
identity; it is not a new spectral-sequence or convergence assertion.

Source: derived here. -/
lemma boundedOriginalTotalFinitePostnikovGradeReader_eq (n a : ℤ) (l : ℕ)
    {i j : Fin (l + 1)} (f : i ⟶ j) :
    boundedOriginalTotalFinitePostnikovGradeReader
      F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l f =
        (FilteredObject.gradedPieceProjection f).app (PF n a l) := by
  have h := (FilteredObject.gradedPieceProjection f).naturality (eF n a l).hom
  change 𝟙 _ ≫ (FilteredObject.gradedPieceProjection f).app (PF n a l) =
    (FilteredObject.gradedPieceProjection f).app (TF n a l) ≫
      (boundedOriginalTotalFinitePostnikovGradeIso
        F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l f).hom at h
  exact (by simpa only [Category.id_comp] using h).symm

/-- **The actual grade reader is epic.** The original finite image-step quotient
projection is a cokernel projection, and its computed comparison retains that
same projection. Thus the reader is epic without any spectral-sequence premise.

Source: derived here. -/
lemma boundedOriginalTotalFinitePostnikovGradeReader_epi (n a : ℤ) (l : ℕ)
    {i j : Fin (l + 1)} (f : i ⟶ j) :
    Epi (boundedOriginalTotalFinitePostnikovGradeReader
      F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l f) := by
  rw [boundedOriginalTotalFinitePostnikovGradeReader_eq]
  change Epi (cokernel.π ((PF n a l).filtration.diagram.map f))
  infer_instance

/-- **The original finite step sequence with native right-derived grade.** For
$f:i\to j$, use the unchanged original-total filtration transition and the
computed quotient reader into the same right-derived Postnikov grade.

Source: derived here. -/
def boundedOriginalTotalFinitePostnikovGradeSequence (n a : ℤ) (l : ℕ)
    {i j : Fin (l + 1)} (f : i ⟶ j) : ShortComplex D :=
  ShortComplex.mk ((TF n a l).filtration.diagram.map f)
    (boundedOriginalTotalFinitePostnikovGradeReader
      F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l f) (by
      change (TF n a l).filtration.diagram.map f ≫
        (cokernel.π ((TF n a l).filtration.diagram.map f) ≫
          (boundedOriginalTotalFinitePostnikovGradeIso
            F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l f).hom) = 0
      rw [← Category.assoc, cokernel.condition, zero_comp])

/-- **Computed isomorphism of the original graded short sequence.** Identity
maps on both finite step domains and the earned grade comparison identify the
native original-total cokernel sequence with the native-grade reader sequence.

Source: derived here. -/
def boundedOriginalTotalFinitePostnikovGradeSequenceIso (n a : ℤ) (l : ℕ)
    {i j : Fin (l + 1)} (f : i ⟶ j) :
    FilteredObject.gradedPieceSequence f (TF n a l) ≅
      boundedOriginalTotalFinitePostnikovGradeSequence
        F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l f :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (boundedOriginalTotalFinitePostnikovGradeIso
      F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l f)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
    (by simp only [Iso.refl_hom, Category.id_comp]; rfl)

/-- **Short exactness of the actual original-total grade sequence.** The monic
filtration transition and quotient reader form a short exact sequence into the
native right-derived grade. The source sequence is the existing native cokernel
sequence, and the computed component isomorphism transports its short exactness.

Source: derived here. -/
lemma boundedOriginalTotalFinitePostnikovGradeSequence_shortExact
    (n a : ℤ) (l : ℕ) {i j : Fin (l + 1)} (f : i ⟶ j) :
    (boundedOriginalTotalFinitePostnikovGradeSequence
      F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l f).ShortExact :=
  ShortComplex.shortExact_of_iso
    (boundedOriginalTotalFinitePostnikovGradeSequenceIso
      F M hneg bound hbelow A hA α w R hR π hπ hzero hI n a l f)
    (FilteredObject.gradedPieceSequence_shortExact f (TF n a l))

end HomologicalComplex₂
