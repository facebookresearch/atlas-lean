/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntHorseshoeData
public import Mathlib.Algebra.Homology.HomologicalBicomplex

/-!
# The commuting bicomplex of the integer horseshoes

The first index is the original integer degree, the second the natural
resolution degree. The original differential is the actual horseshoe
projection onto boundaries followed by the two inclusions. Its square and
augmentation identity follow from the horseshoe rows themselves.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.CartanEilenbergHorseshoesInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (P : CartanEilenbergHorseshoesInt A)

/-- The outgoing horseshoe projection in successor notation. -/
def termProjection (p : ℤ) :
    (P.termResolution (p + 1)).complex ⟶ (P.boundaryResolution p).complex := by
  simpa only [add_sub_cancel_right] using (P.termHorseshoe (p + 1)).p

@[reassoc]
theorem term_inclusion_projection (p : ℤ) :
    (P.termHorseshoe (p + 1)).i ≫ P.termProjection p = 0 := by
  simpa only [add_sub_cancel_right] using (P.termHorseshoe (p + 1)).zero

@[reassoc]
theorem termProjection_π (p : ℤ) :
    P.termProjection p ≫ (P.boundaryResolution p).π =
      (P.termResolution (p + 1)).π ≫
        (ChainComplex.single₀ C).map (A.toBoundariesSuccInt p) := by
  simpa only [add_sub_cancel_right] using
    (P.termHorseshoe (p + 1)).p_augmentation

/-- Lift the original differential through the actual two horseshoe rows. -/
def termDifferential (p : ℤ) :
    (P.termResolution (p + 1)).complex ⟶ (P.termResolution p).complex :=
  P.termProjection p ≫ (P.cyclesHorseshoe p).i ≫ (P.termHorseshoe p).i

@[reassoc]
theorem termDifferential_comp (p : ℤ) :
    P.termDifferential (p + 1) ≫ P.termDifferential p = 0 := by
  simp only [termDifferential, Category.assoc]
  rw [← Category.assoc (P.termHorseshoe (p + 1)).i,
    P.term_inclusion_projection p]
  simp

@[reassoc]
theorem termDifferential_π (p : ℤ) :
    P.termDifferential p ≫ (P.termResolution p).π =
      (P.termResolution (p + 1)).π ≫
        (ChainComplex.single₀ C).map (A.d (p + 1) p) := by
  have hiT := (P.termHorseshoe p).i_augmentation
  have hiZ := (P.cyclesHorseshoe p).i_augmentation
  change (P.termHorseshoe p).i ≫ (P.termResolution p).π =
      (P.cyclesResolution p).π ≫ (ChainComplex.single₀ C).map (A.iCycles p) at hiT
  change (P.cyclesHorseshoe p).i ≫ (P.cyclesResolution p).π =
      (P.boundaryResolution p).π ≫
        (ChainComplex.single₀ C).map (kernel.ι (A.homologyπ p)) at hiZ
  simp only [termDifferential, Category.assoc]
  rw [hiT, reassoc_of% hiZ, reassoc_of% P.termProjection_π p,
    ← Functor.map_comp, ← Functor.map_comp, A.toBoundariesSuccInt_iCycles p]

/-- The integer chain complex of genuine ordinary term resolutions. -/
def bicomplex : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℕ) :=
  ChainComplex.of (fun p => (P.termResolution p).complex)
    (fun p => P.termDifferential p) (fun p => P.termDifferential_comp p)

@[simp]
theorem bicomplex_X (p : ℤ) :
    P.bicomplex.X p = (P.termResolution p).complex := rfl

@[simp]
theorem bicomplex_d (p : ℤ) :
    P.bicomplex.d (p + 1) p = P.termDifferential p :=
  ChainComplex.of_d _ _ p

/-- The actual original-degree augmentation in resolution degree zero. -/
def augmentation : (P.bicomplex.flip).X 0 ⟶ A :=
  ChainComplex.ofHom (fun p => (P.termResolution p).π.f 0) (fun p => by
    have h := HomologicalComplex.congr_hom (P.termDifferential_π p) 0
    change (P.termResolution (p + 1)).π.f 0 ≫ A.d (p + 1) p =
      (P.bicomplex.d (p + 1) p).f 0 ≫ (P.termResolution p).π.f 0
    rw [P.bicomplex_d p]
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using h.symm)

@[simp]
theorem augmentation_f (p : ℤ) :
    P.augmentation.f p = (P.termResolution p).π.f 0 := rfl

/-- The actual incoming resolution differential is annihilated by the
original augmentation. -/
@[reassoc]
theorem augmentation_vertical_zero (p : ℤ) :
    (P.bicomplex.X p).d 1 0 ≫ P.augmentation.f p = 0 := by
  have h := ((P.termResolution p).π).comm 1 0
  have hz : ((ChainComplex.single₀ C).obj (A.X p)).d 1 0 = 0 := rfl
  simpa only [bicomplex_X, augmentation_f, hz, comp_zero] using h.symm

theorem bicomplex_projective (p : ℤ) (n : ℕ) :
    Projective ((P.bicomplex.X p).X n) := by
  change Projective ((P.termResolution p).complex.X n)
  infer_instance

/-- The chosen nested horseshoes preserve every zero original column. -/
theorem of_bicomplex_X_isZero [HasProjectiveResolutions C]
    (A : ChainComplex C ℤ) (p : ℤ) (h : IsZero (A.X p)) (n : ℕ) :
    IsZero ((((of A).bicomplex).X p).X n) :=
  of_term_X_isZero A p h n

/-- The ordinary-enough-injectives construction has zero opposite columns. -/
theorem ofEnoughInjectives_bicomplex_X_isZero [EnoughInjectives C]
    (A : CochainComplex C ℤ) (p : ℤ) (h : IsZero (A.X p)) (n : ℕ) :
    IsZero ((((ofEnoughInjectives A).bicomplex).X p).X n) :=
  ofEnoughInjectives_term_X_isZero A p h n

end CategoryTheory.CartanEilenbergHorseshoesInt
