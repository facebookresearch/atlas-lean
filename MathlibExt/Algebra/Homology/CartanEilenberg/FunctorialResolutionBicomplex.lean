/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Injective.ExactResolutionOpposite
public import MathlibExt.Algebra.Homology.CartanEilenberg.Int
public import MathlibExt.Algebra.Homology.CartanEilenberg.ExactFunctorBoundaries

/-!
# The actual bicomplex of an exact resolution functor

An exact projective-resolution functor is applied to every original chain
term and extended from nonnegative to integer resolution degrees by the
native shape embedding. The degree functors retain the canonical extension
isomorphisms, their actual vertical maps and the original natural augmentation.
Negative resolution degrees vanish, and zero original terms have zero columns.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.ExactProjectiveResolutionFunctor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (D : ExactProjectiveResolutionFunctor C)

/-- Apply the actual resolution functor in the original degree, then extend
its nonnegative resolution index to the full integer grid by zero. -/
def bicomplexFunctor : ChainComplex C ℤ ⥤
    HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  (D.R ⋙ ComplexShape.embeddingDownNatToInt.extendFunctor C).mapHomologicalComplex
    (ComplexShape.down ℤ)

/-- The original commuting bicomplex, before any total is selected. -/
abbrev bicomplex (A : ChainComplex C ℤ) := D.bicomplexFunctor.obj A

/-- The actual resolution-degree-q term functor in the integer grid. -/
def termFunctor (q : ℕ) : C ⥤ C :=
  D.R ⋙ ComplexShape.embeddingDownNatToInt.extendFunctor C ⋙
    HomologicalComplex.eval C (ComplexShape.down ℤ) (q : ℤ)

instance termFunctor_additive (q : ℕ) : (D.termFunctor q).Additive := by
  dsimp only [termFunctor]
  infer_instance

/-- The native extension comparison identifies this term with the original
resolution-degree-q evaluation. -/
def termFunctorIso (q : ℕ) : D.termFunctor q ≅
    D.R ⋙ HomologicalComplex.eval C (ComplexShape.down ℕ) q :=
  isoWhiskerLeft D.R (ComplexShape.embeddingDownNatToInt.extendFunctorCompEvalIso C
    (i := q) (i' := (q : ℤ)) rfl)

/-- The term comparison is exactly the native integer-extension comparison. -/
@[simp]
theorem termFunctorIso_app (X : C) (q : ℕ) :
    (D.termFunctorIso q).app X =
      (D.R.obj X).extendXIso ComplexShape.embeddingDownNatToInt rfl := rfl

instance termFunctor_preservesHomology (q : ℕ) : (D.termFunctor q).PreservesHomology := by
  apply ((Functor.exact_tfae (D.termFunctor q)).out 1 3).mp
  intro T hT
  exact ShortComplex.shortExact_of_iso (T.mapNatIso (D.termFunctorIso q)).symm
    (hT.map (D.R ⋙ HomologicalComplex.eval C (ComplexShape.down ℕ) q))

/-- The actual vertical differential is a natural transformation of the
original term functors. -/
def termDifferential (q : ℕ) : D.termFunctor (q + 1) ⟶ D.termFunctor q :=
  whiskerLeft (D.R ⋙ ComplexShape.embeddingDownNatToInt.extendFunctor C)
    (HomologicalComplex.dNatTrans C (ComplexShape.down ℤ) ((q + 1 : ℕ) : ℤ) (q : ℤ))

/-- Extension preserves the original vertical differential through its native
coordinate isomorphisms. -/
@[reassoc]
theorem termDifferential_comp_termFunctorIso (X : C) (q : ℕ) :
    (D.termDifferential q).app X ≫ (D.termFunctorIso q).hom.app X =
      (D.termFunctorIso (q + 1)).hom.app X ≫ (D.R.obj X).d (q + 1) q := by
  change ((D.R.obj X).extend ComplexShape.embeddingDownNatToInt).d
      ((q + 1 : ℕ) : ℤ) (q : ℤ) ≫
        ((D.R.obj X).extendXIso ComplexShape.embeddingDownNatToInt rfl).hom = _
  rw [HomologicalComplex.extend_d_eq _ _ rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, termFunctorIso_app]

/-- The original horizontal row is the actual term functor applied to the
original complex, with no change of original degree or differential. -/
def rowIso (A : ChainComplex C ℤ) (q : ℕ) :
    (D.bicomplex A).flip.X (q : ℤ) ≅
      ((D.termFunctor q).mapHomologicalComplex (ComplexShape.down ℤ)).obj A := Iso.refl _

/-- The original natural resolution augmentation, evaluated in degree zero. -/
def augmentationAtZero : D.R ⋙ HomologicalComplex.eval C (ComplexShape.down ℕ) 0 ⟶ 𝟭 C where
  app X := (D.augmentation.app X).f 0
  naturality := by
    intro X Y f
    have h := HomologicalComplex.congr_hom (D.augmentation.naturality f) 0
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using h

/-- The actual resolution-degree-zero row retains the original augmentation
through the native zero-extension comparison. -/
def rowZeroAugmentationNatTrans : D.termFunctor 0 ⟶ 𝟭 C :=
  (D.termFunctorIso 0).hom ≫ D.augmentationAtZero

/-- The actual original row-zero augmentation in the integer bicomplex. -/
def bicomplexAugmentation (A : ChainComplex C ℤ) : (D.bicomplex A).flip.X 0 ⟶ A where
  f p := D.rowZeroAugmentationNatTrans.app (A.X p)
  comm' p p' _ := by
    change D.rowZeroAugmentationNatTrans.app (A.X p) ≫ A.d p p' =
      (D.termFunctor 0).map (A.d p p') ≫ D.rowZeroAugmentationNatTrans.app (A.X p')
    exact (D.rowZeroAugmentationNatTrans.naturality (A.d p p')).symm

/-- Its original-degree-p component is the native extension comparison
followed by the original resolution augmentation. -/
@[simp]
theorem bicomplexAugmentation_f (A : ChainComplex C ℤ) (p : ℤ) :
    (D.bicomplexAugmentation A).f p =
      (D.termFunctorIso 0).hom.app (A.X p) ≫ (D.augmentation.app (A.X p)).f 0 := rfl

/-- The actual vertical map into the augmentation row is annihilated. -/
theorem bicomplexAugmentation_vertical_zero (A : ChainComplex C ℤ) (p : ℤ) :
    ((D.bicomplex A).X p).d 1 0 ≫ (D.bicomplexAugmentation A).f p = 0 := by
  rw [D.bicomplexAugmentation_f]
  change (D.termDifferential 0).app (A.X p) ≫
    ((D.termFunctorIso 0).hom.app (A.X p) ≫ (D.augmentation.app (A.X p)).f 0) = 0
  rw [← Category.assoc, D.termDifferential_comp_termFunctorIso, Category.assoc]
  rw [(D.resolution (A.X p)).complex_d_comp_π_f_zero, comp_zero]

/-- Native shape extension vanishes in every negative resolution degree. -/
theorem bicomplex_vanishes (A : ChainComplex C ℤ) (p q : ℤ) (hq : q < 0) :
    IsZero (((D.bicomplex A).X p).X q) :=
  (D.R.obj (A.X p)).isZero_extend_X ComplexShape.embeddingDownNatToInt q
    ((ComplexShape.notMem_range_embeddingDownNatToInt_iff q).mpr hq)

/-- Every actual integer-grid term is projective, including the zero terms
outside the native nonnegative resolution shape. -/
theorem bicomplex_projective (A : ChainComplex C ℤ) (p q : ℤ) :
    Projective (((D.bicomplex A).X p).X q) := by
  classical
  by_cases hq : ∃ n : ℕ, ComplexShape.embeddingDownNatToInt.f n = q
  · obtain ⟨n, hn⟩ := hq
    exact Projective.of_iso
      ((D.R.obj (A.X p)).extendXIso ComplexShape.embeddingDownNatToInt hn).symm
      (D.projective (A.X p) n)
  · apply IsZero.projective
    exact (D.R.obj (A.X p)).isZero_extend_X ComplexShape.embeddingDownNatToInt q
      (by simpa only [not_exists] using hq)

/-- The exact additive resolution functor keeps every column over an original
zero term equal to a zero column. -/
theorem bicomplex_col_zero (A : ChainComplex C ℤ) (p : ℤ) (hp : IsZero (A.X p)) (q : ℤ) :
    IsZero (((D.bicomplex A).X p).X q) := by
  classical
  by_cases hq : ∃ n : ℕ, ComplexShape.embeddingDownNatToInt.f n = q
  · obtain ⟨n, hn⟩ := hq
    have h0 : IsZero ((D.R.obj (A.X p)).X n) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      have h := congrArg (fun f : A.X p ⟶ A.X p =>
        (D.R ⋙ HomologicalComplex.eval C (ComplexShape.down ℕ) n).map f)
        ((IsZero.iff_id_eq_zero _).mp hp)
      simpa only [Functor.map_id, Functor.map_zero] using h
    let e := (D.R.obj (A.X p)).extendXIso ComplexShape.embeddingDownNatToInt hn
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_mono e.hom).1
    simp only [Category.id_comp, zero_comp]
    exact h0.eq_of_tgt e.hom 0
  · exact (D.R.obj (A.X p)).isZero_extend_X ComplexShape.embeddingDownNatToInt q
      (by simpa only [not_exists] using hq)

/-- Both original directions commute as maps of the actual bicomplex. -/
@[reassoc]
theorem horizontal_vertical_comm (A : ChainComplex C ℤ) (p p' q q' : ℤ) :
    ((D.bicomplex A).d p p').f q ≫ ((D.bicomplex A).X p').d q q' =
      ((D.bicomplex A).X p).d q q' ≫ ((D.bicomplex A).d p p').f q' :=
  ((D.bicomplex A).d p p').comm q q'

/-- The original row augmentation is natural for every original complex map. -/
@[reassoc]
theorem bicomplexMap_comp_augmentation {A B : ChainComplex C ℤ} (f : A ⟶ B) :
    colZeroMap (D.bicomplexFunctor.map f) ≫ D.bicomplexAugmentation B =
      D.bicomplexAugmentation A ≫ f := by
  ext p
  change (D.termFunctor 0).map (f.f p) ≫ D.rowZeroAugmentationNatTrans.app (B.X p) =
    D.rowZeroAugmentationNatTrans.app (A.X p) ≫ f.f p
  exact D.rowZeroAugmentationNatTrans.naturality (f.f p)

end CategoryTheory.ExactProjectiveResolutionFunctor
