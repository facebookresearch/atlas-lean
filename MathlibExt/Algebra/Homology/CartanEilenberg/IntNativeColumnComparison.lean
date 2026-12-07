/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntColumnQuasiIsoReduction
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntAugmentationMaps
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Native comparison maps of integer CE columns

The original CE boundary and homology resolution data earn a projective
resolution in each column. A map of input terms therefore gives the native
projective-resolution comparison in every nonnegative resolution degree.
The original columns have no negative resolution degrees, so their native
quotient projections identify them with the extensions of these same
projective resolutions. This extends the comparison to the full integer
resolution coordinate, retaining the literal degree-zero augmentation.

Columnwise comparisons alone need not commute strictly with the horizontal
differential. When both inputs are supported in the same single original
degree, the CE column-zero field kills every other column, so the constructed
comparison does give an actual bicomplex map. This special case constructs
the comparison map rather than accepting an output isomorphism or lift.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B E : ChainComplex C ℤ}

/-- Native projective comparison on the actual nonnegative CE column resolutions. -/
def nativeColumnComparison (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) (q : ℤ) :
    colCx P.bicomplex q ⟶ colCx Q.bicomplex q :=
  ProjectiveResolution.lift (f.f q) (P.columnResolution q) (Q.columnResolution q)

/-- The comparison retains the original column augmentation. -/
@[reassoc]
theorem nativeColumnComparison_augmentation (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) (q : ℤ) :
    nativeColumnComparison P Q f q ≫ Q.columnAugmentation q =
      P.columnAugmentation q ≫ (ChainComplex.single₀ C).map (f.f q) := by
  exact ProjectiveResolution.lift_commutes (f.f q) (P.columnResolution q) (Q.columnResolution q)

/-- In degree zero this is the literal original CE augmentation equation. -/
@[reassoc]
theorem nativeColumnComparison_augmentation_zero (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) (q : ℤ) :
    (nativeColumnComparison P Q f q).f 0 ≫ Q.aug.f q = P.aug.f q ≫ f.f q := by
  have h := congrArg (fun g => g.f 0) (nativeColumnComparison_augmentation P Q f q)
  simpa only [HomologicalComplex.comp_f, P.columnAugmentation_f_zero,
    Q.columnAugmentation_f_zero, ChainComplex.single₀_map_f_zero] using h

/-- The original negative resolution degrees vanish, so the column is supported
on the same native nonnegative embedding used by its projective resolution. -/
instance column_strictlySupported (P : CartanEilenbergResolutionInt A) (q : ℤ) :
    (P.bicomplex.X q).IsStrictlySupported ComplexShape.embeddingDownNatToInt where
  isZero r hr := P.vanishes q r (by
    by_contra h
    have he : ComplexShape.embeddingDownNatToInt.f r.toNat = r := by
      change (r.toNat : ℤ) = r
      exact Int.toNat_of_nonneg (by omega)
    exact hr r.toNat he)

/-- The actual original integer column, identified with the native extension
of its nonnegative projective resolution. -/
def nativeColumnExtensionIso (P : CartanEilenbergResolutionInt A) (q : ℤ) :
    P.bicomplex.X q ≅
      (ComplexShape.embeddingDownNatToInt.extendFunctor C).obj (P.columnResolution q).complex :=
  asIso ((P.bicomplex.X q).πStupidTrunc ComplexShape.embeddingDownNatToInt)

/-- Extend the native comparison to the original integer column through these actual projections. -/
def fullIntegerColumnComparison (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) (q : ℤ) :
    P.bicomplex.X q ⟶ Q.bicomplex.X q :=
  (nativeColumnExtensionIso P q).hom ≫
    (ComplexShape.embeddingDownNatToInt.extendFunctor C).map
      (nativeColumnComparison P Q f q) ≫ (nativeColumnExtensionIso Q q).inv

/-- Degree zero of the integer comparison is precisely the native nonnegative comparison component. -/
@[simp]
theorem fullIntegerColumnComparison_f_zero (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) (q : ℤ) :
    (fullIntegerColumnComparison P Q f q).f 0 = (nativeColumnComparison P Q f q).f 0 := by
  dsimp only [fullIntegerColumnComparison, nativeColumnExtensionIso, asIso_hom, asIso_inv]
  simp only [HomologicalComplex.comp_f, HomologicalComplex.inv_f_apply]
  change ((P.bicomplex.X q).πStupidTrunc ComplexShape.embeddingDownNatToInt).f 0 ≫
    (HomologicalComplex.extendMap (nativeColumnComparison P Q f q)
      ComplexShape.embeddingDownNatToInt).f 0 ≫
      inv (((Q.bicomplex.X q).πStupidTrunc ComplexShape.embeddingDownNatToInt).f 0) = _
  rw [HomologicalComplex.extendMap_f _ _ (i := 0) rfl,
    HomologicalComplex.πStupidTrunc_f, HomologicalComplex.πStupidTruncf_eq _ _ 0,
    HomologicalComplex.πStupidTrunc_f, HomologicalComplex.πStupidTruncf_eq _ _ 0]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The actual integer comparison retains the original degree-zero CE augmentation. -/
@[reassoc]
theorem fullIntegerColumnComparison_augmentation_zero
    (P : CartanEilenbergResolutionInt A) (Q : CartanEilenbergResolutionInt B)
    (f : A ⟶ B) (q : ℤ) :
    (fullIntegerColumnComparison P Q f q).f 0 ≫ Q.aug.f q = P.aug.f q ≫ f.f q := by
  rw [fullIntegerColumnComparison_f_zero]
  exact nativeColumnComparison_augmentation_zero P Q f q

/-- A column over a zero input term is the zero complex, by the original CE field. -/
theorem isZero_column_of_input_isZero (P : CartanEilenbergResolutionInt A)
    (q : ℤ) (hq : IsZero (A.X q)) : IsZero (P.bicomplex.X q) := by
  apply (IsZero.iff_id_eq_zero _).2
  ext r
  exact (P.col_zero q hq r).eq_of_src _ _

/-- For inputs supported in one common original degree, native column comparisons
assemble into a strict map of the original bicomplexes. -/
@[simps f]
def singletonBicomplexComparison (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) (q₀ : ℤ)
    (hA : ∀ q : ℤ, q ≠ q₀ → IsZero (A.X q))
    (hB : ∀ q : ℤ, q ≠ q₀ → IsZero (B.X q)) : P.bicomplex ⟶ Q.bicomplex where
  f q := if hq : q = q₀ then fullIntegerColumnComparison P Q f q else 0
  comm' q q' h := by
    by_cases hq : q = q₀
    · have hq' : q' ≠ q₀ := by
        change q' + 1 = q at h
        omega
      exact (isZero_column_of_input_isZero Q q' (hB q' hq')).eq_of_tgt _ _
    · exact (isZero_column_of_input_isZero P q (hA q hq)).eq_of_src _ _

/-- The constructed strict bicomplex comparison has the literal input augmentation square. -/
@[reassoc]
theorem singletonBicomplexComparison_augmentation
    (P : CartanEilenbergResolutionInt A) (Q : CartanEilenbergResolutionInt B)
    (f : A ⟶ B) (q₀ : ℤ)
    (hA : ∀ q : ℤ, q ≠ q₀ → IsZero (A.X q))
    (hB : ∀ q : ℤ, q ≠ q₀ → IsZero (B.X q)) :
    colZeroMap (singletonBicomplexComparison P Q f q₀ hA hB) ≫ Q.aug = P.aug ≫ f := by
  ext q
  change ((singletonBicomplexComparison P Q f q₀ hA hB).f q).f 0 ≫ Q.aug.f q =
    P.aug.f q ≫ f.f q
  by_cases hq : q = q₀
  · simp only [singletonBicomplexComparison_f, dif_pos hq]
    exact fullIntegerColumnComparison_augmentation_zero P Q f q
  · exact (P.col_zero q (hA q hq) 0).eq_of_src _ _

end CategoryTheory.CartanEilenbergResolutionInt
