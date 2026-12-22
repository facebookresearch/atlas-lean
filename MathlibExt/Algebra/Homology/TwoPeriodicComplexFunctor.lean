/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.TwoPeriodicComplexExactness
public import MathlibExt.Algebra.Homology.TwoPeriodicComplexMaps
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Functorial transport of two-object periodic data

An additive functor maps the specified two objects and differentials.
Explicit term charts identify its native mapped complex with the complex
of the mapped data and commute with every compatible term-map pair.
Preservation of short-complex homology transports the two exactness laws.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v u' v'

namespace CategoryTheory.TwoPeriodicComplexData

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {B : Type u'} [Category.{v'} B] [Abelian B]
variable (D : TwoPeriodicComplexData C) (F : C ⥤ B) [F.Additive]

/-- Apply the native additive functor to the specified periodic data. -/
def functorMap : TwoPeriodicComplexData B where
  P₀ := F.obj D.P₀
  P₁ := F.obj D.P₁
  d₀₁ := F.map D.d₀₁
  d₁₀ := F.map D.d₁₀
  zero₀ := by rw [← F.map_comp, D.zero₀, F.map_zero]
  zero₁ := by rw [← F.map_comp, D.zero₁, F.map_zero]

/-- The term chart for the native mapped complex. -/
def functorTermIso (n : ℕ) : F.obj (D.term n) ≅ (D.functorMap F).term n :=
  if h : Even n then
    F.mapIso (D.termIsoEven n h) ≪≫ ((D.functorMap F).termIsoEven n h).symm
  else
    F.mapIso (D.termIsoOdd n h) ≪≫ ((D.functorMap F).termIsoOdd n h).symm

@[reassoc]
theorem functorTermIso_even (n : ℕ) (h : Even n) :
    (D.functorTermIso F n).hom ≫ ((D.functorMap F).termIsoEven n h).hom =
      F.map (D.termIsoEven n h).hom := by
  simp only [functorTermIso, dif_pos h, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem functorTermIso_odd (n : ℕ) (h : ¬ Even n) :
    (D.functorTermIso F n).hom ≫ ((D.functorMap F).termIsoOdd n h).hom =
      F.map (D.termIsoOdd n h).hom := by
  simp only [functorTermIso, dif_neg h, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The constructed native complex commutes with mapping the actual periodic data. -/
def functorComplexIso : (F.mapHomologicalComplex (.down ℕ)).obj D.complex ≅
    (D.functorMap F).complex :=
  HomologicalComplex.Hom.isoOfComponents (D.functorTermIso F) (fun i j hij => by
    simp only [ComplexShape.down_Rel] at hij
    subst i
    change (D.functorTermIso F (j + 1)).hom ≫
        (D.functorMap F).complex.d (j + 1) j =
      F.map (D.complex.d (j + 1) j) ≫ (D.functorTermIso F j).hom
    by_cases h : Even j
    · have h' : ¬ Even (j + 1) := by
        simpa only [Nat.even_add_one, not_not] using h
      apply (cancel_mono ((D.functorMap F).termIsoEven j h).hom).1
      rw [Category.assoc, (D.functorMap F).complex_d_even j h, ← Category.assoc,
        D.functorTermIso_odd F (j + 1) h']
      rw [Category.assoc, D.functorTermIso_even F j h]
      simpa only [F.map_comp] using congrArg F.map (D.complex_d_even j h).symm
    · have h' : Even (j + 1) := by simpa only [Nat.even_add_one] using h
      apply (cancel_mono ((D.functorMap F).termIsoOdd j h).hom).1
      rw [Category.assoc, (D.functorMap F).complex_d_odd j h, ← Category.assoc,
        D.functorTermIso_even F (j + 1) h']
      rw [Category.assoc, D.functorTermIso_odd F j h]
      simpa only [F.map_comp] using congrArg F.map (D.complex_d_odd j h).symm)

@[simp]
theorem functorComplexIso_hom_f (n : ℕ) :
    (D.functorComplexIso F).hom.f n = (D.functorTermIso F n).hom := rfl

@[simp]
theorem functorMap_id : D.functorMap (𝟭 C) = D := by cases D; rfl

/-- A homology-preserving functor retains the first periodic exactness law. -/
theorem functorMap_even_exact [F.PreservesHomology] (h₀ : D.evenShortComplex.Exact) :
    (D.functorMap F).evenShortComplex.Exact := by
  change (D.evenShortComplex.map F).Exact
  exact h₀.map F

/-- A homology-preserving functor retains the second periodic exactness law. -/
theorem functorMap_odd_exact [F.PreservesHomology] (h₁ : D.oddShortComplex.Exact) :
    (D.functorMap F).oddShortComplex.Exact := by
  change (D.oddShortComplex.map F).Exact
  exact h₁.map F

namespace Hom

variable {D} {E : TwoPeriodicComplexData C}

/-- The two given term maps are mapped by the same native functor. -/
def functorMap (φ : Hom D E) : Hom (D.functorMap F) (E.functorMap F) where
  f₀ := F.map φ.f₀
  f₁ := F.map φ.f₁
  comm₀₁ := by
    change F.map D.d₀₁ ≫ F.map φ.f₁ = F.map φ.f₀ ≫ F.map E.d₀₁
    rw [← F.map_comp, ← F.map_comp, φ.comm₀₁]
  comm₁₀ := by
    change F.map D.d₁₀ ≫ F.map φ.f₀ = F.map φ.f₁ ≫ F.map E.d₁₀
    rw [← F.map_comp, ← F.map_comp, φ.comm₁₀]

/-- The native mapped chain map commutes with the constructed term charts. -/
@[reassoc]
theorem functorComplexIso_naturality (φ : Hom D E) :
    (F.mapHomologicalComplex (.down ℕ)).map φ.complexMap ≫ (E.functorComplexIso F).hom =
      (D.functorComplexIso F).hom ≫ (φ.functorMap F).complexMap := by
  apply HomologicalComplex.hom_ext
  intro n
  change F.map (φ.complexMap.f n) ≫ (E.functorTermIso F n).hom =
    (D.functorTermIso F n).hom ≫ (φ.functorMap F).complexMap.f n
  by_cases h : Even n
  · apply (cancel_mono ((E.functorMap F).termIsoEven n h).hom).1
    rw [Category.assoc, E.functorTermIso_even F n h]
    rw [Category.assoc, (φ.functorMap F).complexMap_even n h, ← Category.assoc,
      D.functorTermIso_even F n h]
    simpa only [F.map_comp] using congrArg F.map (φ.complexMap_even n h)
  · apply (cancel_mono ((E.functorMap F).termIsoOdd n h).hom).1
    rw [Category.assoc, E.functorTermIso_odd F n h]
    rw [Category.assoc, (φ.functorMap F).complexMap_odd n h, ← Category.assoc,
      D.functorTermIso_odd F n h]
    simpa only [F.map_comp] using congrArg F.map (φ.complexMap_odd n h)

end Hom
end CategoryTheory.TwoPeriodicComplexData
