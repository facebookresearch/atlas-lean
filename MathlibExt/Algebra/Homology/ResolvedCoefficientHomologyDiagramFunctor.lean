/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolvedCoefficientHomotopyFunctor

/-!
# Native resolved homology, functorially in the fixed complex

The existing resolved coefficient homology functors and their actual complex
maps form a functor on fixed complexes. The native homotopy-category homology
factors give a natural comparison of diagram functors. This retains the
literal chosen coefficient resolutions and calibrates both comparison maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w

namespace ModuleCat.ResolvedCoefficientTensor

variable (R : Type u) [CommRing R]
local notation "C" => ModuleCat.{max u w} R
local notation "D" => ModuleCat.{v} R
local notation "E" => ModuleCat.{max u v w} R
local notation "c" => ComplexShape.down ℕ
local notation "F" => ModuleCat.tensorBifunctorAt.{u, v, max u w} R

local instance (K : ChainComplex D ℕ) (P : ChainComplex C ℕ) :
    HomologicalComplex.HasMapBifunctor K P F c :=
  HomologicalComplex₂.hasTotalDownNat _

local notation "T" => F.map₂HomologicalComplex c c c

/-- The actual resolved coefficient homology construction on fixed-complex maps. -/
def resolvedHomologyComplexFunctor (n : ℕ) :
    ChainComplex D ℕ ⥤ (C ⥤ E) where
  obj K := homologyFunctor R K n
  map a := complexMap R a n
  map_id K := by
    apply NatTrans.ext
    funext M
    simp only [complexMap, T.map_id, NatTrans.id_app, HomologicalComplex.homologyMap_id]
  map_comp a b := by
    apply NatTrans.ext
    funext M
    simp only [complexMap, T.map_comp, NatTrans.comp_app, HomologicalComplex.homologyMap_comp]

/-- Native homology of the corresponding actual homotopy-category diagram. -/
def homotopyHomologyComplexFunctor (n : ℕ) :
    ChainComplex D ℕ ⥤ (C ⥤ E) where
  obj K := homotopyFunctor R K ⋙ HomotopyCategory.homologyFunctor E c n
  map a := whiskerRight (homotopyTransformation R a)
    (HomotopyCategory.homologyFunctor E c n)
  map_id K := by rw [homotopyTransformation_id, whiskerRight_id]
  map_comp a b := by rw [homotopyTransformation_comp, whiskerRight_comp]

/-- The native homology factor preserves actual fixed-complex maps as a
square of coefficient natural transformations. -/
@[reassoc]
theorem homotopyFunctorHomologyIso_complex_naturality
    {K L : ChainComplex D ℕ} (a : K ⟶ L) (n : ℕ) :
    whiskerRight (homotopyTransformation R a)
        (HomotopyCategory.homologyFunctor E c n) ≫
      (homotopyFunctorHomologyIso R L n).hom =
    (homotopyFunctorHomologyIso R K n).hom ≫ complexMap R a n := by
  apply NatTrans.ext
  funext M
  exact (HomotopyCategory.homologyFunctorFactors E c n).hom.naturality
    ((T.map a).app (projectiveResolution M).complex)

/-- The actual native factor is natural on both the fixed-complex and
coefficient categories, with the original resolved maps. -/
def resolvedHomologyDiagramFactor (n : ℕ) :
    homotopyHomologyComplexFunctor.{u, v, w} R n ≅
      resolvedHomologyComplexFunctor.{u, v, w} R n :=
  NatIso.ofComponents (fun K => homotopyFunctorHomologyIso R K n)
    (fun a => homotopyFunctorHomologyIso_complex_naturality R a n)

/-- The inverse homotopy-category comparison calibrates to the literal
reverse homology map on the same actual coefficient resolution. -/
@[reassoc]
theorem homotopyComparison_homology_inverse_calibration
    {K L : ChainComplex D ℕ} (h : HomotopyEquiv K L) (M : C) (n : ℕ) :
    (homotopyFunctorHomologyIso R L n).inv.app M ≫
        (HomotopyCategory.homologyFunctor E c n).map
          ((homotopyFunctorComparison R h).inv.app M) ≫
        (homotopyFunctorHomologyIso R K n).hom.app M =
      (complexHomologyIso R h M n).inv := by
  have hn := (HomotopyCategory.homologyFunctorFactors E c n).hom.naturality
    (complexHomotopyEquiv R h M).inv
  rw [Category.assoc, hn, ← Category.assoc]
  simp only [homotopyFunctorHomologyIso, homotopyFunctorComparison,
    HomotopyCategory.isoOfHomotopyEquiv, Iso.inv_hom_id_app_assoc]
  rfl

end ModuleCat.ResolvedCoefficientTensor
