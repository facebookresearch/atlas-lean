/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainComplex.PairZeroCyclesComplexComparison
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# The actual pair-resolution coefficient bicomplex

Applying native zeroth cycles to the strict pair resolution of every term
of an arbitrary integer cochain complex gives an actual commuting double
cochain complex. Its natural comparison is the original inner complex
with the earned alternating differential. Native zero extension and
opposite functors put those same objects and maps on the product-total
integer grid. No CE record or infinity comparison is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uR uM

namespace CochainComplex

variable {R : Type uR} [Ring R]

/-- The actual strict resolution coefficient double complex, before
extending its nonnegative resolution coordinate. -/
def pairCoefficientDoubleComplex
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} R) ℕ) ℤ) :
    CochainComplex (CochainComplex (ModuleCat.{uM} R) ℕ) ℤ := by
  letI : (zeroCyclesFunctor (R := R) :
      CochainComplex (ModuleCat.{uM} R) ℕ ⥤ ModuleCat.{uM} R).Additive :=
    zeroCyclesFunctor_additive
  exact ((pairResolutionFunctor (R := R) ⋙
    (zeroCyclesFunctor (R := R)).mapHomologicalComplex (.up ℕ)).mapHomologicalComplex
      (.up ℤ)).obj A

/-- The actual natural cycles/resolution comparison retains the entire
outer cochain complex, including its original integer differentials. -/
def pairCoefficientDoubleComplexIso
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} R) ℕ) ℤ) :
    pairCoefficientDoubleComplex A ≅
      ((alternatingDifferentialFunctor (R := R)).mapHomologicalComplex (.up ℤ)).obj A := by
  letI : (zeroCyclesFunctor (R := R) :
      CochainComplex (ModuleCat.{uM} R) ℕ ⥤ ModuleCat.{uM} R).Additive :=
    zeroCyclesFunctor_additive
  exact HomologicalComplex.isoOfComponents
    (fun q => zeroCyclesPairResolutionComplexIso (A.X q)) (by
      intro q q' hq
      exact ((zeroCyclesPairResolutionNatIso (R := R)).hom.naturality (A.d q q')).symm)

/-- Native zero extension puts the same actual coefficient double
complex on the full integer resolution grid. -/
def pairCoefficientIntBicomplex
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} R) ℕ) ℤ) :
    HomologicalComplex₂ (ModuleCat.{uM} R) (.up ℤ) (.up ℤ) :=
  ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{uM} R)).mapHomologicalComplex
    (.up ℤ)).obj (pairCoefficientDoubleComplex A)

/-- Forgetting the coefficient module and dualizing both actual complex
directions gives the original product-total shape in abelian groups. -/
def pairCoefficientProductBicomplex
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} R) ℕ) ℤ) :
    HomologicalComplex₂ Ab.{uM}ᵒᵖ (.down ℤ) (.down ℤ) :=
  ((HomologicalComplex.opFunctor Ab.{uM} (.up ℤ)).mapHomologicalComplex (.down ℤ)).obj
    ((((forget₂ (ModuleCat.{uM} R) Ab.{uM}).mapHomologicalComplex (.up ℤ)).
      mapHomologicalComplex (.up ℤ)).obj (pairCoefficientIntBicomplex A)).op

/-- The same native coefficient bicomplex with the original inner
alternating maps, for computing actual product coordinates. -/
def alternatingProductBicomplex
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} R) ℕ) ℤ) :
    HomologicalComplex₂ Ab.{uM}ᵒᵖ (.down ℤ) (.down ℤ) :=
  ((HomologicalComplex.opFunctor Ab.{uM} (.up ℤ)).mapHomologicalComplex (.down ℤ)).obj
    ((((forget₂ (ModuleCat.{uM} R) Ab.{uM}).mapHomologicalComplex (.up ℤ)).
      mapHomologicalComplex (.up ℤ)).obj
        (((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{uM} R)).mapHomologicalComplex
          (.up ℤ)).obj
            (((alternatingDifferentialFunctor (R := R)).mapHomologicalComplex (.up ℤ)).obj A))).op

/-- The coefficient/product-grid comparison is built by the native
extension, forgetful and opposite functors applied to the earned actual
double-complex isomorphism. It is not a supplied total or infinity chart. -/
def pairCoefficientProductBicomplexIso
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} R) ℕ) ℤ) :
    pairCoefficientProductBicomplex A ≅ alternatingProductBicomplex A :=
  ((HomologicalComplex.opFunctor Ab.{uM} (.up ℤ)).mapHomologicalComplex (.down ℤ)).mapIso
    ((HomologicalComplex.opFunctor (CochainComplex Ab.{uM} ℤ) (.up ℤ)).mapIso
      (((((forget₂ (ModuleCat.{uM} R) Ab.{uM}).mapHomologicalComplex (.up ℤ)).
        mapHomologicalComplex (.up ℤ)).mapIso
          (((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{uM} R)).mapHomologicalComplex
            (.up ℤ)).mapIso (pairCoefficientDoubleComplexIso A))).symm.op))

/-- The actual original nonnegative cell of the alternating product
bicomplex is the original module cell, through native zero extension. -/
def alternatingProductCellNatIso
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} R) ℕ) ℤ) (q : ℤ) (n : ℕ) :
    Opposite.unop (((alternatingProductBicomplex A).X q).X (n : ℤ)) ≅
      (forget₂ (ModuleCat.{uM} R) Ab.{uM}).obj ((A.X q).X n) :=
  (forget₂ (ModuleCat.{uM} R) Ab.{uM}).mapIso
    ((alternatingDifferentialComplex (A.X q)).extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl))

/-- Original negative resolution cells vanish by native zero-extension
support. This is a statement about the actual bicomplex cells. -/
theorem alternatingProductCell_isZero_negative
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} R) ℕ) ℤ)
    (q r : ℤ) (hr : r < 0) :
    IsZero (Opposite.unop (((alternatingProductBicomplex A).X q).X r)) := by
  have hz := (alternatingDifferentialComplex (A.X q)).isZero_extend_X
    ComplexShape.embeddingUpNat r (by
      intro n hn
      change (n : ℤ) = r at hn
      omega)
  have h := congrArg (fun f => (forget₂ (ModuleCat.{uM} R) Ab.{uM}).map f)
    ((IsZero.iff_id_eq_zero _).mp hz)
  apply (IsZero.iff_id_eq_zero _).mpr
  simpa only [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] using h

/-- The same support property in the original opposite-category
bicomplex, for using its actual tail and total APIs. -/
theorem alternatingProductBicomplex_vanishes_negative
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} R) ℕ) ℤ)
    (q r : ℤ) (hr : r < 0) :
    IsZero (((alternatingProductBicomplex A).X q).X r) := by
  have h := congrArg Quiver.Hom.op
    ((IsZero.iff_id_eq_zero _).mp (alternatingProductCell_isZero_negative A q r hr))
  apply (IsZero.iff_id_eq_zero _).mpr
  simpa only [op_id, op_zero] using h

/-- The original outer coefficient map is recovered exactly by the
native cell charts, before taking any total or homology. -/
@[reassoc]
theorem alternatingProductCellNatIso_outer_d
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} R) ℕ) ℤ)
    (q q' : ℤ) (n : ℕ) :
    (alternatingProductCellNatIso A q n).inv ≫
        (((alternatingProductBicomplex A).d q' q).f (n : ℤ)).unop ≫
        (alternatingProductCellNatIso A q' n).hom =
      (forget₂ (ModuleCat.{uM} R) Ab.{uM}).map ((A.d q q').f n) := by
  change (forget₂ (ModuleCat.{uM} R) Ab.{uM}).map
        ((alternatingDifferentialComplex (A.X q)).extendXIso ComplexShape.embeddingUpNat rfl).inv ≫
      (forget₂ (ModuleCat.{uM} R) Ab.{uM}).map
        ((HomologicalComplex.extendMap
          ((alternatingDifferentialFunctor (R := R)).map (A.d q q'))
          ComplexShape.embeddingUpNat).f (n : ℤ)) ≫
      (forget₂ (ModuleCat.{uM} R) Ab.{uM}).map
        ((alternatingDifferentialComplex (A.X q')).extendXIso ComplexShape.embeddingUpNat rfl).hom = _
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The original inner coefficient differential is recovered with its
earned alternating resolution sign at every nonnegative cell. -/
@[reassoc]
theorem alternatingProductCellNatIso_inner_d
    (A : CochainComplex (CochainComplex (ModuleCat.{uM} R) ℕ) ℤ)
    (q : ℤ) (n : ℕ) :
    (alternatingProductCellNatIso A q n).inv ≫
        (((alternatingProductBicomplex A).X q).d ((n + 1 : ℕ) : ℤ) (n : ℤ)).unop ≫
        (alternatingProductCellNatIso A q (n + 1)).hom =
      ((n + 1 : ℕ) : ℤ).negOnePow •
        (forget₂ (ModuleCat.{uM} R) Ab.{uM}).map ((A.X q).d n (n + 1)) := by
  change (forget₂ (ModuleCat.{uM} R) Ab.{uM}).map
        ((alternatingDifferentialComplex (A.X q)).extendXIso ComplexShape.embeddingUpNat rfl).inv ≫
      (forget₂ (ModuleCat.{uM} R) Ab.{uM}).map
        (((alternatingDifferentialComplex (A.X q)).extend ComplexShape.embeddingUpNat).d
          (n : ℤ) ((n + 1 : ℕ) : ℤ)) ≫
      (forget₂ (ModuleCat.{uM} R) Ab.{uM}).map
        ((alternatingDifferentialComplex (A.X q)).extendXIso ComplexShape.embeddingUpNat rfl).hom = _
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    HomologicalComplex.extend_d_eq (alternatingDifferentialComplex (A.X q))
      ComplexShape.embeddingUpNat rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    alternatingDifferentialComplex, CochainComplex.of_d]
  change (forget₂ (ModuleCat.{uM} R) Ab.{uM}).map
      (((((n + 1 : ℕ) : ℤ).negOnePow : ℤˣ) : ℤ) • (A.X q).d n (n + 1)) =
    (((((n + 1 : ℕ) : ℤ).negOnePow : ℤˣ) : ℤ) •
      (forget₂ (ModuleCat.{uM} R) Ab.{uM}).map ((A.X q).d n (n + 1))
  exact CategoryTheory.Functor.map_zsmul _

end CochainComplex
