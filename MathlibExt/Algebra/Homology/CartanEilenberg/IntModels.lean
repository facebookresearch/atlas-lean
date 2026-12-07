/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua, Avocado
-/

module

public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import MathlibExt.Algebra.Homology.CartanEilenberg.Int
public import MathlibExt.Algebra.Homology.BicomplexTotalAugmentationInt
public import MathlibExt.CategoryTheory.Functor.Opposite

/-!
# Actual total models of integer Cartan--Eilenberg resolutions

A coefficient functor is applied to the given bicomplex in both directions.
The left model is the homology of its original native total. The right model
is the unop of that same total in the opposite category, hence uses products
and keeps the original degree labels. Each total is supplied for its actual
bicomplex; no global product or coproduct existence is a model premise.

The augmentations below are the actual chain maps determined by the given
resolution-degree-zero row and its vertical compatibility. No resolution
independence, total quasi-isomorphism or derived-model agreement is asserted.
-/

@[expose] public noncomputable section

universe uC vC uD vD

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

namespace Functor

/-- Apply the original functor in both directions of the integer bicomplex. -/
def mapBicomplexIntFunctor (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) ⥤
      HomologicalComplex₂ D (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  (F.mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
    (ComplexShape.down ℤ)

/-- The actual degreewise image of a bicomplex. -/
abbrev mapBicomplexInt (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)) :=
  F.mapBicomplexIntFunctor.obj K

/-- The original native total of the degreewise image of the supplied model. -/
def leftMappedTotalInt (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)
    [(F.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)] :
    ChainComplex D ℤ :=
  (F.mapBicomplexInt Q.bicomplex).total (ComplexShape.down ℤ)

/-- The homology of the actual mapped native total, with the given integer degree. -/
def leftHyperDerivedOfInt (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (A : ChainComplex C ℤ) (Q : CartanEilenbergResolutionInt A)
    [(F.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)] (n : ℤ) : D :=
  (F.leftMappedTotalInt Q).homology n

/-- An actual bicomplex map induces the homology map of its mapped native total. -/
def leftHyperDerivedBicomplexMapInt (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {A B : ChainComplex C ℤ}
    (P : CartanEilenbergResolutionInt A) (Q : CartanEilenbergResolutionInt B)
    [(F.mapBicomplexInt P.bicomplex).HasTotal (ComplexShape.down ℤ)]
    [(F.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)]
    (w : P.bicomplex ⟶ Q.bicomplex) (n : ℤ) :
    F.leftHyperDerivedOfInt A P n ⟶ F.leftHyperDerivedOfInt B Q n :=
  homologyMap (HomologicalComplex₂.total.map (F.mapBicomplexIntFunctor.map w)
    (ComplexShape.down ℤ)) n

@[simp]
theorem leftHyperDerivedBicomplexMapInt_id (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)
    [(F.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)] (n : ℤ) :
    F.leftHyperDerivedBicomplexMapInt Q Q (𝟙 Q.bicomplex) n = 𝟙 _ := by
  simp [leftHyperDerivedBicomplexMapInt, leftHyperDerivedOfInt, leftMappedTotalInt]

@[reassoc]
theorem leftHyperDerivedBicomplexMapInt_comp (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {A B E : ChainComplex C ℤ}
    (P : CartanEilenbergResolutionInt A) (Q : CartanEilenbergResolutionInt B)
    (R : CartanEilenbergResolutionInt E)
    [(F.mapBicomplexInt P.bicomplex).HasTotal (ComplexShape.down ℤ)]
    [(F.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)]
    [(F.mapBicomplexInt R.bicomplex).HasTotal (ComplexShape.down ℤ)]
    (w : P.bicomplex ⟶ Q.bicomplex) (v : Q.bicomplex ⟶ R.bicomplex) (n : ℤ) :
    F.leftHyperDerivedBicomplexMapInt P R (w ≫ v) n =
      F.leftHyperDerivedBicomplexMapInt P Q w n ≫
        F.leftHyperDerivedBicomplexMapInt Q R v n := by
  simp [leftHyperDerivedBicomplexMapInt, leftHyperDerivedOfInt, leftMappedTotalInt,
    homologyMap_comp]

/-- The unop of the original mapped total in the opposite category. -/
def rightMappedTotalInt (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (A : CochainComplex C ℤ) (Q : CartanEilenbergResolutionInt A.op)
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)] :
    CochainComplex D ℤ :=
  (F.op.leftMappedTotalInt Q).unop

/-- The right total-model cohomology object is the dual of left total-model homology. -/
def rightHyperDerivedOfInt (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (A : CochainComplex C ℤ) (Q : CartanEilenbergResolutionInt A.op)
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)] (n : ℤ) : D :=
  Opposite.unop (F.op.leftHyperDerivedOfInt A.op Q n)

/-- Native opposite-complex homology identifies the actual product total's cohomology. -/
def rightMappedTotalHomologyIsoInt (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (A : CochainComplex C ℤ) (Q : CartanEilenbergResolutionInt A.op)
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)] (n : ℤ) :
    (F.rightMappedTotalInt A Q).homology n ≅ F.rightHyperDerivedOfInt A Q n :=
  (F.op.leftMappedTotalInt Q).homologyUnop n

/-- Dualize the actual total-homology map; the supplied bicomplex map has the
opposite direction because the original resolution is in the opposite category. -/
def rightHyperDerivedBicomplexMapInt (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {A B : CochainComplex C ℤ}
    (P : CartanEilenbergResolutionInt A.op) (Q : CartanEilenbergResolutionInt B.op)
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (ComplexShape.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)]
    (w : Q.bicomplex ⟶ P.bicomplex) (n : ℤ) :
    F.rightHyperDerivedOfInt A P n ⟶ F.rightHyperDerivedOfInt B Q n :=
  (F.op.leftHyperDerivedBicomplexMapInt Q P w n).unop

@[simp]
theorem rightHyperDerivedBicomplexMapInt_id (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {A : CochainComplex C ℤ} (Q : CartanEilenbergResolutionInt A.op)
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)] (n : ℤ) :
    F.rightHyperDerivedBicomplexMapInt Q Q (𝟙 Q.bicomplex) n = 𝟙 _ := by
  simp [rightHyperDerivedBicomplexMapInt, rightHyperDerivedOfInt,
    leftHyperDerivedBicomplexMapInt, leftHyperDerivedOfInt, leftMappedTotalInt]

@[reassoc]
theorem rightHyperDerivedBicomplexMapInt_comp (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {A B E : CochainComplex C ℤ}
    (P : CartanEilenbergResolutionInt A.op) (Q : CartanEilenbergResolutionInt B.op)
    (R : CartanEilenbergResolutionInt E.op)
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (ComplexShape.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)]
    [(F.op.mapBicomplexInt R.bicomplex).HasTotal (ComplexShape.down ℤ)]
    (w : Q.bicomplex ⟶ P.bicomplex) (v : R.bicomplex ⟶ Q.bicomplex) (n : ℤ) :
    F.rightHyperDerivedBicomplexMapInt P R (v ≫ w) n =
      F.rightHyperDerivedBicomplexMapInt P Q w n ≫
        F.rightHyperDerivedBicomplexMapInt Q R v n := by
  simp [rightHyperDerivedBicomplexMapInt, rightHyperDerivedOfInt,
    leftHyperDerivedBicomplexMapInt, leftHyperDerivedOfInt, leftMappedTotalInt,
    homologyMap_comp]

end Functor

namespace CartanEilenbergResolutionInt

variable {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)

/-- The supplied original native coproduct total. -/
def totalComplex [Q.bicomplex.HasTotal (ComplexShape.down ℤ)] : ChainComplex C ℤ :=
  Q.bicomplex.total (ComplexShape.down ℤ)

/-- The actual total augmentation, obtained from `aug` and its vertical zero law. -/
def totalAugmentation [Q.bicomplex.HasTotal (ComplexShape.down ℤ)] :
    Q.totalComplex ⟶ A :=
  Q.bicomplex.totalAugmentationDownInt A Q.aug Q.aug_vertical_zero

@[reassoc]
theorem ιTotal_totalAugmentation_zero [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    (p : ℤ) :
    Q.bicomplex.ιTotal (ComplexShape.down ℤ) p 0 p (by simp) ≫
      Q.totalAugmentation.f p = Q.aug.f p :=
  Q.bicomplex.ι_totalAugmentationComponentDownInt_zero A Q.aug p

@[reassoc]
theorem ιTotal_totalAugmentation_ne_zero [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    (p q : ℤ) (hq : q ≠ 0) :
    Q.bicomplex.ιTotal (ComplexShape.down ℤ) p q (p + q) rfl ≫
      Q.totalAugmentation.f (p + q) = 0 :=
  Q.bicomplex.ι_totalAugmentationComponentDownInt_ne_zero A Q.aug p q (p + q) rfl hq

/-- The original row augmentation after applying the coefficient functor. -/
def mappedAugmentation (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    (F.mapBicomplexInt Q.bicomplex).flip.X 0 ⟶
      (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj A :=
  (F.mapHomologicalComplex (ComplexShape.down ℤ)).map Q.aug

@[simp]
theorem mappedAugmentation_f (F : C ⥤ D) [F.PreservesZeroMorphisms] (p : ℤ) :
    (Q.mappedAugmentation F).f p = F.map (Q.aug.f p) := rfl

/-- The mapped augmentation kills the actual mapped vertical differential. -/
@[reassoc]
theorem mappedAugmentation_vertical_zero (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (p : ℤ) :
    ((F.mapBicomplexInt Q.bicomplex).X p).d 1 0 ≫
      (Q.mappedAugmentation F).f p = 0 := by
  change F.map ((Q.bicomplex.X p).d 1 0) ≫ F.map (Q.aug.f p) = 0
  exact (F.map_comp ((Q.bicomplex.X p).d 1 0) (Q.aug.f p)).symm.trans
    ((congrArg F.map (Q.aug_vertical_zero p)).trans (F.map_zero _ _))

/-- The actual total augmentation after degreewise application of `F`. -/
def mappedTotalAugmentation (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [(F.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)] :
    F.leftMappedTotalInt Q ⟶ (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj A :=
  (F.mapBicomplexInt Q.bicomplex).totalAugmentationDownInt _
    (Q.mappedAugmentation F) (Q.mappedAugmentation_vertical_zero F)

@[reassoc]
theorem ιTotal_mappedTotalAugmentation_zero (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [(F.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)] (p : ℤ) :
    (F.mapBicomplexInt Q.bicomplex).ιTotal (ComplexShape.down ℤ) p 0 p (by simp) ≫
      (Q.mappedTotalAugmentation F).f p = F.map (Q.aug.f p) :=
  (F.mapBicomplexInt Q.bicomplex).ι_totalAugmentationComponentDownInt_zero _
    (Q.mappedAugmentation F) p

end CartanEilenbergResolutionInt

end CategoryTheory

namespace CochainComplex

open CategoryTheory

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- The right Cartan--Eilenberg model is the existing left model in the opposite category. -/
abbrev InjectiveCartanEilenbergResolutionInt (A : CochainComplex C ℤ) :=
  CartanEilenbergResolutionInt A.op

namespace InjectiveCartanEilenbergResolutionInt

variable {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)

/-- Dualize both actual complex directions, without rebuilding a bicomplex. -/
def cochainBicomplex : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  ((HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj Q.bicomplex.op

@[simp]
theorem cochainBicomplex_X_X (p q : ℤ) :
    ((Q.cochainBicomplex).X p).X q = Opposite.unop ((Q.bicomplex.X p).X q) := rfl

/-- Original projective entries in the opposite category are actual injective entries. -/
theorem injective (p q : ℤ) : Injective (((Q.cochainBicomplex).X p).X q) := by
  change Injective (Opposite.unop ((Q.bicomplex.X p).X q))
  exact CategoryTheory.Injective.injective_iff_projective_op.mpr (Q.projective p q)

/-- The original product total is the native opposite total with the original labels. -/
def productTotalComplex [Q.bicomplex.HasTotal (ComplexShape.down ℤ)] : CochainComplex C ℤ :=
  (CategoryTheory.CartanEilenbergResolutionInt.totalComplex Q).unop

/-- The actual cochain augmentation is the dual of the original total augmentation. -/
def productTotalAugmentation [Q.bicomplex.HasTotal (ComplexShape.down ℤ)] :
    A ⟶ Q.productTotalComplex :=
  (HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).map
    (CategoryTheory.CartanEilenbergResolutionInt.totalAugmentation Q).op

/-- The actual product projection in the native diagonal coordinates. -/
def πTotal [Q.bicomplex.HasTotal (ComplexShape.down ℤ)] (p q n : ℤ) (h : p + q = n) :
    Q.productTotalComplex.X n ⟶ Opposite.unop ((Q.bicomplex.X p).X q) :=
  (Q.bicomplex.ιTotal (ComplexShape.down ℤ) p q n h).unop

/-- The actual mapped product projection, with the given `HasTotal` instance. -/
def πMappedTotal (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)]
    (p q n : ℤ) (h : p + q = n) :
    (F.rightMappedTotalInt A Q).X n ⟶ F.obj (Opposite.unop ((Q.bicomplex.X p).X q)) :=
  ((F.op.mapBicomplexInt Q.bicomplex).ιTotal (ComplexShape.down ℤ) p q n h).unop

/-- The actual product augmentation projects to the original degree-zero row augmentation. -/
@[reassoc]
theorem productTotalAugmentation_πTotal_zero
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)] (p : ℤ) :
    Q.productTotalAugmentation.f p ≫ Q.πTotal p 0 p (by simp) =
      (Q.aug.f p).unop := by
  have h := Q.ιTotal_totalAugmentation_zero p
  have h' := congrArg
    (fun g : ((Q.bicomplex.X p).X 0) ⟶ A.op.X p => g.unop) h
  change (Q.totalAugmentation.f p).unop ≫
    (Q.bicomplex.ιTotal (ComplexShape.down ℤ) p 0 p (by simp)).unop = (Q.aug.f p).unop
  exact (CategoryTheory.unop_comp (C := C)
    (f := Q.bicomplex.ιTotal (ComplexShape.down ℤ) p 0 p (by simp))
    (g := Q.totalAugmentation.f p)).symm.trans h'

/-- Every nonzero resolution coordinate is killed by the actual product augmentation. -/
@[reassoc]
theorem productTotalAugmentation_πTotal_ne_zero
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)] (p q : ℤ) (hq : q ≠ 0) :
    Q.productTotalAugmentation.f (p + q) ≫ Q.πTotal p q (p + q) rfl = 0 := by
  have h := Q.ιTotal_totalAugmentation_ne_zero p q hq
  have h' := congrArg
    (fun g : ((Q.bicomplex.X p).X q) ⟶ A.op.X (p + q) => g.unop) h
  change (Q.totalAugmentation.f (p + q)).unop ≫
    (Q.bicomplex.ιTotal (ComplexShape.down ℤ) p q (p + q) rfl).unop = 0
  exact ((CategoryTheory.unop_comp (C := C)
      (f := Q.bicomplex.ιTotal (ComplexShape.down ℤ) p q (p + q) rfl)
      (g := Q.totalAugmentation.f (p + q))).symm.trans h').trans
    (unop_zero (C := C) ((Q.bicomplex.X p).X q) (A.op.X (p + q)))

/-- The actual mapped cochain augmentation is obtained by the native unop functor. -/
def mappedProductTotalAugmentation (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)] :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A ⟶ F.rightMappedTotalInt A Q :=
  (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map
    (Q.mappedTotalAugmentation F.op).op

/-- Its resolution-degree-zero projection is the actual coefficient map of the
original cochain augmentation component. -/
@[reassoc]
theorem mappedProductTotalAugmentation_πMappedTotal_zero
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)] (p : ℤ) :
    (Q.mappedProductTotalAugmentation F).f p ≫ Q.πMappedTotal F p 0 p (by simp) =
      F.map ((Q.aug.f p).unop) := by
  have h := Q.ιTotal_mappedTotalAugmentation_zero F.op p
  have h' := congrArg
    (fun g : ((F.op.mapBicomplexInt Q.bicomplex).X p).X 0 ⟶
      ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).obj A.op).X p => g.unop) h
  change ((Q.mappedTotalAugmentation F.op).f p).unop ≫
    ((F.op.mapBicomplexInt Q.bicomplex).ιTotal (ComplexShape.down ℤ) p 0 p (by simp)).unop =
      F.map ((Q.aug.f p).unop)
  exact (CategoryTheory.unop_comp (C := D)
    (f := (F.op.mapBicomplexInt Q.bicomplex).ιTotal (ComplexShape.down ℤ) p 0 p (by simp))
    (g := (Q.mappedTotalAugmentation F.op).f p)).symm.trans h'

end InjectiveCartanEilenbergResolutionInt

end CochainComplex
