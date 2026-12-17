/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.FunctorialResolutionBicomplex

/-!
# Actual boundary, cycle and homology rows of the functorial bicomplex

Exactness identifies each actual horizontal boundary, cycle and homology
row with the original resolution of that original object. The native
comparisons are natural for the actual vertical differential, so the
identifications are isomorphisms of the whole resolution complexes. They
preserve the original augmentation in degree zero.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.ExactProjectiveResolutionFunctor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (D : ExactProjectiveResolutionFunctor C)

/-- The actual original column is the original resolution complex,
through the native nonnegative extension comparisons. -/
def columnComplexIso (A : ChainComplex C ℤ) (p : ℤ) :
    colCx (D.bicomplex A) p ≅ D.R.obj (A.X p) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (D.termFunctorIso q).app (A.X p)) (fun q q' hq => by
      change q' + 1 = q at hq
      subst q
      symm
      exact D.termDifferential_comp_termFunctorIso (A.X p) q')

/-- The actual boundary row is the original resolution of the original
boundary kernel, with its original vertical maps. -/
def boundaryComplexIso (A : ChainComplex C ℤ) (p : ℤ) :
    hBoundaries (D.bicomplex A) p ≅ D.R.obj (A.boundaries p) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (mapBoundariesFunctorIso (D.termFunctor q) (ComplexShape.down ℤ) p).app A ≪≫
      (D.termFunctorIso q).app (A.boundaries p)) (fun q q' hq => by
      change q' + 1 = q at hq
      subst q
      symm
      simp only [hBoundaries, ChainComplex.of_d]
      change boundariesMap
          (((D.termDifferential q').mapHomologicalComplex (ComplexShape.down ℤ)).app A) p ≫
            (((mapBoundariesFunctorIso (D.termFunctor q') (ComplexShape.down ℤ) p).app A).hom ≫
              (D.termFunctorIso q').hom.app (A.boundaries p)) =
        (((mapBoundariesFunctorIso (D.termFunctor (q' + 1)) (ComplexShape.down ℤ) p).app A).hom ≫
          (D.termFunctorIso (q' + 1)).hom.app (A.boundaries p)) ≫
            (D.R.obj (A.boundaries p)).d (q' + 1) q'
      rw [← Category.assoc, mapBoundariesFunctorIso_naturality_transformation A p
        (D.termFunctor (q' + 1)) (D.termFunctor q') (D.termDifferential q')]
      rw [Category.assoc, D.termDifferential_comp_termFunctorIso]
      simp only [Category.assoc])

/-- The actual native-cycle row is the original resolution of the original
native cycles, with the same original vertical maps. -/
def cyclesComplexIso (A : ChainComplex C ℤ) (p : ℤ) :
    hCycles (D.bicomplex A) p ≅ D.R.obj (A.cycles p) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (A.sc p).mapCyclesIso (D.termFunctor q) ≪≫
      (D.termFunctorIso q).app (A.cycles p)) (fun q q' hq => by
      change q' + 1 = q at hq
      subst q
      symm
      change ShortComplex.cyclesMap ((A.sc p).mapNatTrans (D.termDifferential q')) ≫
          (((A.sc p).mapCyclesIso (D.termFunctor q')).hom ≫
            (D.termFunctorIso q').hom.app (A.cycles p)) =
        (((A.sc p).mapCyclesIso (D.termFunctor (q' + 1))).hom ≫
          (D.termFunctorIso (q' + 1)).hom.app (A.cycles p)) ≫
            (D.R.obj (A.cycles p)).d (q' + 1) q'
      rw [← Category.assoc, ← ShortComplex.mapCyclesIso_hom_comp_app_cycles
        (A.sc p) (D.termDifferential q')]
      rw [Category.assoc, D.termDifferential_comp_termFunctorIso]
      simp only [Category.assoc])

/-- The actual native-homology row is the original resolution of the
original native homology, with the same original vertical maps. -/
def homologyComplexIso (A : ChainComplex C ℤ) (p : ℤ) :
    hHomologyCx (D.bicomplex A) p ≅ D.R.obj (A.homology p) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (mapHomologyFunctorIso p (D.termFunctor q)).app A ≪≫
      (D.termFunctorIso q).app (A.homology p)) (fun q q' hq => by
      change q' + 1 = q at hq
      subst q
      symm
      change homologyMap
          (((D.termDifferential q').mapHomologicalComplex (ComplexShape.down ℤ)).app A) p ≫
            (((mapHomologyFunctorIso p (D.termFunctor q')).app A).hom ≫
              (D.termFunctorIso q').hom.app (A.homology p)) =
        (((mapHomologyFunctorIso p (D.termFunctor (q' + 1))).app A).hom ≫
          (D.termFunctorIso (q' + 1)).hom.app (A.homology p)) ≫
            (D.R.obj (A.homology p)).d (q' + 1) q'
      rw [← Category.assoc, mapHomologyFunctorIso_naturality_transformation A p
        (D.termFunctor (q' + 1)) (D.termFunctor q') (D.termDifferential q')]
      rw [Category.assoc, D.termDifferential_comp_termFunctorIso]
      simp only [Category.assoc])

private theorem cyclesComparison_id (T : ShortComplex C) :
    (T.mapCyclesIso (𝟭 C)).hom = 𝟙 T.cycles := by
  apply (cancel_mono T.iCycles).1
  simpa only [Functor.id_map, Category.id_comp] using
    T.mapCyclesIso_hom_iCycles (𝟭 C)

private theorem homologyComparison_id (T : ShortComplex C) :
    (T.mapHomologyIso (𝟭 C)).hom = 𝟙 T.homology := by
  apply (cancel_epi T.homologyπ).1
  rw [T.homologyπ_comp_mapHomologyIso_hom (𝟭 C), cyclesComparison_id]
  simp only [Functor.id_map, Category.id_comp, Category.comp_id]

private theorem boundariesComparison_id (A : ChainComplex C ℤ) (p : ℤ) :
    ((mapBoundariesFunctorIso (𝟭 C) (ComplexShape.down ℤ) p).app A).hom =
      𝟙 (A.boundaries p) := by
  apply (cancel_mono (kernel.ι (A.homologyπ p))).1
  rw [mapBoundariesFunctorIso_hom_ι, cyclesComparison_id]
  simp only [Functor.id_map, Category.id_comp, Category.comp_id]

/-- The column comparison keeps the original actual augmentation. -/
@[simp]
theorem columnComplexIso_comp_augmentation_f_zero (A : ChainComplex C ℤ) (p : ℤ) :
    ((D.columnComplexIso A p).hom ≫ D.augmentation.app (A.X p)).f 0 =
      (D.bicomplexAugmentation A).f p := rfl

/-- The native boundary comparison keeps the actual induced boundary augmentation. -/
@[simp]
theorem boundaryComplexIso_comp_augmentation_f_zero (A : ChainComplex C ℤ) (p : ℤ) :
    ((D.boundaryComplexIso A p).hom ≫ D.augmentation.app (A.boundaries p)).f 0 =
      boundariesMap (D.bicomplexAugmentation A) p := by
  change ((mapBoundariesFunctorIso (D.termFunctor 0) (ComplexShape.down ℤ) p).app A).hom ≫
    D.rowZeroAugmentationNatTrans.app (A.boundaries p) = _
  have h := mapBoundariesFunctorIso_naturality_transformation A p
    (D.termFunctor 0) (𝟭 C) D.rowZeroAugmentationNatTrans
  rw [boundariesComparison_id, Category.comp_id] at h
  exact h.symm

/-- The native cycles comparison keeps the actual induced cycles augmentation. -/
@[simp]
theorem cyclesComplexIso_comp_augmentation_f_zero (A : ChainComplex C ℤ) (p : ℤ) :
    ((D.cyclesComplexIso A p).hom ≫ D.augmentation.app (A.cycles p)).f 0 =
      cyclesMap (D.bicomplexAugmentation A) p := by
  change ((A.sc p).mapCyclesIso (D.termFunctor 0)).hom ≫
    D.rowZeroAugmentationNatTrans.app (A.cycles p) = _
  have h := ShortComplex.mapCyclesIso_hom_comp_app_cycles (A.sc p)
    D.rowZeroAugmentationNatTrans
  rw [cyclesComparison_id, Category.comp_id] at h
  exact h

/-- The native homology comparison keeps the actual induced homology augmentation. -/
@[simp]
theorem homologyComplexIso_comp_augmentation_f_zero (A : ChainComplex C ℤ) (p : ℤ) :
    ((D.homologyComplexIso A p).hom ≫ D.augmentation.app (A.homology p)).f 0 =
      homologyMap (D.bicomplexAugmentation A) p := by
  change ((A.sc p).mapHomologyIso (D.termFunctor 0)).hom ≫
    D.rowZeroAugmentationNatTrans.app (A.homology p) = _
  have h := NatTrans.mapHomologyIso_hom_comp_app_homology D.rowZeroAugmentationNatTrans (A.sc p)
  rw [homologyComparison_id, Category.comp_id] at h
  exact h

end CategoryTheory.ExactProjectiveResolutionFunctor
