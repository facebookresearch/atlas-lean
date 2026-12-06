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

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntComparison

/-!
# Actual column, cycle and total augmentation squares

Every map here is induced by an actual bicomplex map. Its compatibility with
the actual source and target augmentations follows from the original row-zero
augmentation square. The integer complex degree is unrestricted.
-/

@[expose] public noncomputable section

universe uC vC uD vD

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {A B : ChainComplex C ℤ}

/-- The Nat restriction of the original column map. -/
def columnComplexMap (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (w : P.bicomplex ⟶ Q.bicomplex) (p : ℤ) :
    colCx P.bicomplex p ⟶ colCx Q.bicomplex p :=
  (ComplexShape.embeddingDownNatToInt.restrictionFunctor C).map (w.f p)

@[simp]
theorem columnComplexMap_f_zero (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (w : P.bicomplex ⟶ Q.bicomplex) (p : ℤ) :
    (P.columnComplexMap Q w p).f 0 = (colZeroMap w).f p := rfl

/-- The row-zero square `colZeroMap w ≫ Q.aug = P.aug ≫ f` implies the column
augmentation square through the actual degree-zero component. -/
@[reassoc]
theorem columnComplexMap_comp_augmentation (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B)
    (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug ≫ f) (p : ℤ) :
    P.columnComplexMap Q w p ≫ Q.columnAugmentation p =
      P.columnAugmentation p ≫ (ChainComplex.single₀ C).map (f.f p) := by
  apply (ChainComplex.toSingle₀Equiv (colCx P.bicomplex p) (B.X p)).injective
  apply Subtype.ext
  change (P.columnComplexMap Q w p).f 0 ≫ (Q.columnAugmentation p).f 0 =
    (P.columnAugmentation p).f 0 ≫ ((ChainComplex.single₀ C).map (f.f p)).f 0
  rw [P.columnComplexMap_f_zero, Q.columnAugmentation_f_zero,
    P.columnAugmentation_f_zero, ChainComplex.single₀_map_f_zero]
  change (colZeroMap w ≫ Q.aug).f p = (P.aug ≫ f).f p
  exact HomologicalComplex.congr_hom hw p

/-- The actual Nat restriction of the cycles map of the flipped bicomplex map. -/
def cyclesComplexMap (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (w : P.bicomplex ⟶ Q.bicomplex) (p : ℤ) :
    hCycles P.bicomplex p ⟶ hCycles Q.bicomplex p :=
  (ComplexShape.embeddingDownNatToInt.restrictionFunctor C).map
    (((HomologicalComplex.cyclesFunctor C (ComplexShape.down ℤ) p).mapHomologicalComplex
      (ComplexShape.down ℤ)).map
        ((HomologicalComplex₂.flipFunctor C (ComplexShape.down ℤ)
          (ComplexShape.down ℤ)).map w))

@[simp]
theorem cyclesComplexMap_f_zero (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (w : P.bicomplex ⟶ Q.bicomplex) (p : ℤ) :
    (P.cyclesComplexMap Q w p).f 0 = cyclesMap (colZeroMap w) p := rfl

/-- The actual cycle augmentation square is induced by the original row square. -/
@[reassoc]
theorem cyclesComplexMap_comp_augmentation (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B)
    (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug ≫ f) (p : ℤ) :
    P.cyclesComplexMap Q w p ≫ Q.cyclesAugmentation p =
      P.cyclesAugmentation p ≫ (ChainComplex.single₀ C).map (cyclesMap f p) := by
  apply (ChainComplex.toSingle₀Equiv (hCycles P.bicomplex p) (B.cycles p)).injective
  apply Subtype.ext
  change (P.cyclesComplexMap Q w p).f 0 ≫ (Q.cyclesAugmentation p).f 0 =
    (P.cyclesAugmentation p).f 0 ≫ ((ChainComplex.single₀ C).map (cyclesMap f p)).f 0
  rw [P.cyclesComplexMap_f_zero, Q.cyclesAugmentation_f_zero,
    P.cyclesAugmentation_f_zero, ChainComplex.single₀_map_f_zero]
  change cyclesMap (colZeroMap w) p ≫ cyclesMap Q.aug p =
    cyclesMap P.aug p ≫ cyclesMap f p
  have h := congrArg (fun g : (P.bicomplex.flip).X 0 ⟶ B => cyclesMap g p) hw
  exact (cyclesMap_comp (colZeroMap w) Q.aug p).symm.trans
    (h.trans (cyclesMap_comp P.aug f p))

/-- The actual total augmentation respects an actual augmentation square. -/
@[reassoc]
theorem totalAugmentation_naturality (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (ComplexShape.down ℤ)]
    [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]
    (f : A ⟶ B) (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug ≫ f) :
    HomologicalComplex₂.total.map w (ComplexShape.down ℤ) ≫ Q.totalAugmentation =
      P.totalAugmentation ≫ f :=
  totalAugmentationDownInt_naturality P.aug Q.aug
    P.aug_vertical_zero Q.aug_vertical_zero w f hw

variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- Applying `F` to the original row square gives the actual mapped row square. -/
theorem mappedAugmentation_square (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (f : A ⟶ B) (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug ≫ f) :
    colZeroMap (F.mapBicomplexIntFunctor.map w) ≫ Q.mappedAugmentation F =
      P.mappedAugmentation F ≫ (F.mapHomologicalComplex (ComplexShape.down ℤ)).map f := by
  let G := F.mapHomologicalComplex (ComplexShape.down ℤ)
  change G.map (colZeroMap w) ≫ G.map Q.aug = G.map P.aug ≫ G.map f
  exact (G.map_comp (colZeroMap w) Q.aug).symm.trans
    ((G.congr_map hw).trans (G.map_comp P.aug f))

/-- The mapped original total augmentations respect the actual mapped square. -/
@[reassoc]
theorem mappedTotalAugmentation_naturality (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [(F.mapBicomplexInt P.bicomplex).HasTotal (ComplexShape.down ℤ)]
    [(F.mapBicomplexInt Q.bicomplex).HasTotal (ComplexShape.down ℤ)]
    (f : A ⟶ B) (w : P.bicomplex ⟶ Q.bicomplex)
    (hw : colZeroMap w ≫ Q.aug = P.aug ≫ f) :
    HomologicalComplex₂.total.map (F.mapBicomplexIntFunctor.map w) (ComplexShape.down ℤ) ≫
        Q.mappedTotalAugmentation F =
      P.mappedTotalAugmentation F ≫ (F.mapHomologicalComplex (ComplexShape.down ℤ)).map f :=
  totalAugmentationDownInt_naturality (P.mappedAugmentation F) (Q.mappedAugmentation F)
    (P.mappedAugmentation_vertical_zero F) (Q.mappedAugmentation_vertical_zero F)
    (F.mapBicomplexIntFunctor.map w) ((F.mapHomologicalComplex (ComplexShape.down ℤ)).map f)
    (P.mappedAugmentation_square Q F f w hw)

end CategoryTheory.CartanEilenbergResolutionInt
