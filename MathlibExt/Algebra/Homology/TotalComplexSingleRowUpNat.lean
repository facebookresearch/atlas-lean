/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalComplexUpNat
public import Mathlib.Algebra.Homology.Single

public import MathlibExt.Algebra.Homology.TotalComplexSingleColumnUpNat

/-! The canonical outer-degree-zero API is named by its column orientation. -/

/-!
# Row-zero total comparisons

The row-zero bicomplex is the same outer-degree-zero single complex as the
canonical column-zero construction. Its maps, summand reader and natural
total comparison are retained under the row spellings.
-/

@[expose] public noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]

/-- The outer-degree-zero total comparison in the original row spelling. -/
noncomputable abbrev singleRowUpNat
    (A : HomologicalComplex C (ComplexShape.up ℕ)) :
    HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  singleColumnUpNat A

/-- The outer-degree-zero total comparison in the original row spelling. -/
noncomputable abbrev fromSingleRowUpNat
    (A : HomologicalComplex C (ComplexShape.up ℕ)) :
    A ⟶ (singleRowUpNat A).total (ComplexShape.up ℕ) :=
  fromSingleColumnUpNat A

/-- The outer-degree-zero total comparison in the original row spelling. -/
noncomputable abbrev toSingleRowUpNat
    (A : HomologicalComplex C (ComplexShape.up ℕ)) :
    (singleRowUpNat A).total (ComplexShape.up ℕ) ⟶ A :=
  toSingleColumnUpNat A

/-- The outer-degree-zero total comparison in the original row spelling. -/
@[reassoc]
theorem ιTotal_comp_toSingleRowUpNat
    (A : HomologicalComplex C (ComplexShape.up ℕ)) (q : ℕ) :
    (singleRowUpNat A).ιTotal (ComplexShape.up ℕ) 0 q q
        (Nat.zero_add q) ≫
      (toSingleRowUpNat A).f q =
        (HomologicalComplex.singleObjXSelf
          (ComplexShape.up ℕ) 0 A).hom.f q :=
  ιTotal_comp_toSingleColumnUpNat A q

/-- The outer-degree-zero total comparison in the original row spelling. -/
theorem fromSingleRowUpNat_toSingleRowUpNat
    (A : HomologicalComplex C (ComplexShape.up ℕ)) :
    fromSingleRowUpNat A ≫ toSingleRowUpNat A = 𝟙 A :=
  fromSingleColumnUpNat_toSingleColumnUpNat A

/-- The outer-degree-zero total comparison in the original row spelling. -/
theorem toSingleRowUpNat_fromSingleRowUpNat
    (A : HomologicalComplex C (ComplexShape.up ℕ)) :
    toSingleRowUpNat A ≫ fromSingleRowUpNat A =
      𝟙 ((singleRowUpNat A).total (ComplexShape.up ℕ)) :=
  toSingleColumnUpNat_fromSingleColumnUpNat A

/-- The outer-degree-zero total comparison in the original row spelling. -/
noncomputable abbrev singleRowUpNatTotalIso
    (A : HomologicalComplex C (ComplexShape.up ℕ)) :
    (singleRowUpNat A).total (ComplexShape.up ℕ) ≅ A :=
  singleColumnUpNatTotalIso A

/-- The outer-degree-zero total comparison in the original row spelling. -/
noncomputable abbrev singleRowFunctorUpNat :
    HomologicalComplex C (ComplexShape.up ℕ) ⥤
      HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  singleColumnFunctorUpNat (C := C)

/-- The outer-degree-zero total comparison in the original row spelling. -/
theorem singleRowUpNatTotalIso_hom_naturality
    {A B : HomologicalComplex C (ComplexShape.up ℕ)} (f : A ⟶ B) :
    HomologicalComplex₂.total.map (singleRowFunctorUpNat.map f)
          (ComplexShape.up ℕ) ≫
        (singleRowUpNatTotalIso B).hom =
      (singleRowUpNatTotalIso A).hom ≫ f :=
  singleColumnUpNatTotalIso_hom_naturality f

/-- The outer-degree-zero total comparison in the original row spelling. -/
noncomputable abbrev singleRowTotalNatIsoUpNat :
    singleRowFunctorUpNat (C := C) ⋙
        HomologicalComplex₂.totalFunctor C (ComplexShape.up ℕ)
          (ComplexShape.up ℕ) (ComplexShape.up ℕ) ≅
      𝟭 (HomologicalComplex C (ComplexShape.up ℕ)) :=
  singleColumnTotalNatIsoUpNat (C := C)

end HomologicalComplex₂

end
