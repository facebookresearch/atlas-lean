/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntHorseshoeExistence
public import MathlibExt.CategoryTheory.Abelian.Projective.HorseshoeComparison

/-!
# Actual comparison maps between the two-horseshoe CE models

Native resolution lifts and the genuine horseshoe comparison construct a
bicomplex map over every original complex map. The same boundary-resolution
map is reused in the two adjacent horseshoes, so the lifted horizontal
differentials commute. The original augmentations commute strictly.
No strict functor structure on the noncanonical choices is asserted.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B : ChainComplex C ℤ} (f : A ⟶ B)

/-- The original complex map acts on the first actual boundary sequence. -/
def boundariesCyclesShortComplexIntMap (p : ℤ) :
    A.boundariesCyclesShortComplexInt p ⟶ B.boundariesCyclesShortComplexInt p where
  τ₁ := boundariesMap f p
  τ₂ := cyclesMap f p
  τ₃ := homologyMap f p
  comm₁₂ := boundariesMap_ι f p
  comm₂₃ := (homologyπ_naturality f p).symm

@[reassoc]
theorem toBoundariesInt_naturality (p : ℤ) :
    f.f p ≫ B.toBoundariesInt p =
      A.toBoundariesInt p ≫ boundariesMap f (p - 1) := by
  apply (cancel_mono (kernel.ι (B.homologyπ (p - 1)))).1
  apply (cancel_mono (B.iCycles (p - 1))).1
  calc
    ((f.f p ≫ B.toBoundariesInt p) ≫ kernel.ι (B.homologyπ (p - 1))) ≫
        B.iCycles (p - 1) = f.f p ≫ B.d p (p - 1) := by
          simp only [Category.assoc, toBoundariesInt_iCycles]
    _ = A.d p (p - 1) ≫ f.f (p - 1) := f.comm p (p - 1)
    _ = A.toBoundariesInt p ≫ kernel.ι (A.homologyπ (p - 1)) ≫
        A.iCycles (p - 1) ≫ f.f (p - 1) := by
          rw [← A.toBoundariesInt_iCycles p]
          simp only [Category.assoc]
    _ = A.toBoundariesInt p ≫ kernel.ι (A.homologyπ (p - 1)) ≫
        cyclesMap f (p - 1) ≫ B.iCycles (p - 1) := by
          rw [cyclesMap_i]
    _ = ((A.toBoundariesInt p ≫ boundariesMap f (p - 1)) ≫
        kernel.ι (B.homologyπ (p - 1))) ≫ B.iCycles (p - 1) := by
          rw [Category.assoc, boundariesMap_ι]
          simp only [Category.assoc]

/-- The original complex map acts on the second actual boundary sequence. -/
def cyclesTermBoundariesShortComplexIntMap (p : ℤ) :
    A.cyclesTermBoundariesShortComplexInt p ⟶
      B.cyclesTermBoundariesShortComplexInt p where
  τ₁ := cyclesMap f p
  τ₂ := f.f p
  τ₃ := boundariesMap f (p - 1)
  comm₁₂ := cyclesMap_i f p
  comm₂₃ := f.toBoundariesInt_naturality p

end HomologicalComplex

namespace CategoryTheory.CartanEilenbergHorseshoesInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B : ChainComplex C ℤ}
  (P : CartanEilenbergHorseshoesInt A) (Q : CartanEilenbergHorseshoesInt B)
  (f : A ⟶ B)

/-- Compatible comparisons of the two actual horseshoes, sharing each
chosen boundary-resolution map in adjacent original degrees. -/
structure Comparison where
  boundaryMap (p : ℤ) : ProjectiveResolution.Hom
    (P.boundaryResolution p) (Q.boundaryResolution p) (boundariesMap f p)
  homologyMap (p : ℤ) : ProjectiveResolution.Hom
    (P.homologyResolution p) (Q.homologyResolution p) (HomologicalComplex.homologyMap f p)
  cyclesComparison (p : ℤ) : ProjectiveResolution.HorseshoeData.Hom
    (H := P.cyclesHorseshoe p) (H' := Q.cyclesHorseshoe p)
    (φ := f.boundariesCyclesShortComplexIntMap p)
    (u := boundaryMap p) (w := homologyMap p)
  termComparison (p : ℤ) : ProjectiveResolution.HorseshoeData.Hom
    (H := P.termHorseshoe p) (H' := Q.termHorseshoe p)
    (φ := f.cyclesTermBoundariesShortComplexIntMap p)
    (u := (cyclesComparison p).toProjectiveResolutionHom)
    (w := boundaryMap (p - 1))

/-- Native ordinary resolution lifts and horseshoe comparisons supply the
comparison over every original complex map. -/
def comparisonOfMap : Comparison P Q f := by
  let u (p : ℤ) := ProjectiveResolution.liftHom (boundariesMap f p)
    (P.boundaryResolution p) (Q.boundaryResolution p)
  let w (p : ℤ) := ProjectiveResolution.liftHom (homologyMap f p)
    (P.homologyResolution p) (Q.homologyResolution p)
  let hC (p : ℤ) := (ProjectiveResolution.HorseshoeData.nonempty_hom
    (H := P.cyclesHorseshoe p) (H' := Q.cyclesHorseshoe p)
    (φ := f.boundariesCyclesShortComplexIntMap p) (u := u p) (w := w p)).some
  let hT (p : ℤ) := (ProjectiveResolution.HorseshoeData.nonempty_hom
    (H := P.termHorseshoe p) (H' := Q.termHorseshoe p)
    (φ := f.cyclesTermBoundariesShortComplexIntMap p)
    (u := (hC p).toProjectiveResolutionHom) (w := u (p - 1))).some
  exact ⟨u, w, hC, hT⟩

namespace Comparison

variable {P Q f} (c : Comparison P Q f)

abbrev termMap (p : ℤ) : (P.termResolution p).complex ⟶ (Q.termResolution p).complex :=
  (c.termComparison p).hom

@[reassoc]
theorem termMap_projection (p : ℤ) :
    c.termMap (p + 1) ≫ Q.termProjection p =
      P.termProjection p ≫ (c.boundaryMap p).hom := by
  simpa only [add_sub_cancel_right] using (c.termComparison (p + 1)).comm_p

/-- Sharing the actual boundary comparison earns commutation with the
lifted original differential. -/
@[reassoc]
theorem termMap_differential (p : ℤ) :
    c.termMap (p + 1) ≫ Q.termDifferential p =
      P.termDifferential p ≫ c.termMap p := by
  simp only [termDifferential, Category.assoc]
  rw [reassoc_of% c.termMap_projection p,
    reassoc_of% (c.cyclesComparison p).comm_i.symm,
    (c.termComparison p).comm_i.symm]
  simp only [ProjectiveResolution.HorseshoeData.Hom.toProjectiveResolutionHom_hom,
    Category.assoc]

/-- The actual natural-resolution bicomplex comparison. -/
def bicomplexMap : P.bicomplex ⟶ Q.bicomplex :=
  ChainComplex.ofHom (fun p => c.termMap p) (fun p => by
    rw [P.bicomplex_d p, Q.bicomplex_d p]
    exact c.termMap_differential p)

/-- The actual original degree-zero row comparison. -/
def rowZeroMap : P.row 0 ⟶ Q.row 0 :=
  ((flipFunctor C (ComplexShape.down ℤ) (ComplexShape.down ℕ)).map c.bicomplexMap).f 0

@[reassoc]
theorem rowZeroMap_augmentation :
    c.rowZeroMap ≫ Q.augmentation = P.augmentation ≫ f := by
  ext p
  have h := HomologicalComplex.congr_hom (c.termComparison p).augmentation 0
  simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using h

/-- Native zero extension gives the actual integer-grid comparison. -/
def integerBicomplexMap : P.integerBicomplex ⟶ Q.integerBicomplex :=
  ((ComplexShape.embeddingDownNatToInt.extendFunctor C).mapHomologicalComplex
    (ComplexShape.down ℤ)).map c.bicomplexMap

def integerRowZeroMap : P.integerBicomplex.flip.X 0 ⟶ Q.integerBicomplex.flip.X 0 :=
  ((flipFunctor C (ComplexShape.down ℤ) (ComplexShape.down ℤ)).map
    c.integerBicomplexMap).f 0

@[reassoc]
theorem integerRowZeroMap_chart :
    c.integerRowZeroMap ≫ (Q.rowExtendIso 0).hom =
      (P.rowExtendIso 0).hom ≫ c.rowZeroMap := by
  ext p
  change (extendMap (c.termMap p) ComplexShape.embeddingDownNatToInt).f 0 ≫
      ((Q.termResolution p).complex.extendXIso ComplexShape.embeddingDownNatToInt rfl).hom =
    ((P.termResolution p).complex.extendXIso ComplexShape.embeddingDownNatToInt rfl).hom ≫
      (c.termMap p).f 0
  rw [HomologicalComplex.extendMap_f _ _ (i := 0) rfl]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual integer-grid comparison retains the original augmentation
square, with no supplied model comparison or desired map equation. -/
@[reassoc]
theorem integerRowZeroMap_augmentation :
    c.integerRowZeroMap ≫ Q.integerAugmentation = P.integerAugmentation ≫ f := by
  change c.integerRowZeroMap ≫ ((Q.rowExtendIso 0).hom ≫ Q.augmentation) =
    ((P.rowExtendIso 0).hom ≫ P.augmentation) ≫ f
  rw [← Category.assoc, c.integerRowZeroMap_chart, Category.assoc,
    c.rowZeroMap_augmentation, Category.assoc]

end Comparison

end CategoryTheory.CartanEilenbergHorseshoesInt
