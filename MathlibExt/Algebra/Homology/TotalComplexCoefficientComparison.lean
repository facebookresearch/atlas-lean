/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The canonical coefficient comparison and total flip

An additive functor gives a canonical map from the total of the mapped
bicomplex to the mapped original total. Its degree maps are the original
coproduct comparison. The horizontal and vertical signs define a
cochain map, natural in both the bicomplex and the coefficient functor.
The same map commutes with the canonical total-flip Iso.

The construction uses the specified source and mapped totals. Their
coproduct inclusions determine the comparison and its naturality laws.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w₁ w₂ w

namespace HomologicalComplex₂.CoefficientTotal

variable {C : Type u} [Category.{v} C] [Preadditive C]
    {D : Type u'} [Category.{v'} D] [Preadditive D]
    (Φ : C ⥤ D) [Φ.Additive]
    {I₁ : Type w₁} {I₂ : Type w₂} {J : Type w}
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
    [TotalComplexShape c₁ c₂ c] [DecidableEq J]

local notation "Φ₂" => (Φ.mapHomologicalComplex c₂).mapHomologicalComplex c₁

variable (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c] [(Φ₂.obj K).HasTotal c]

/-- The degree map is determined by the mapped summand inclusions. -/
def comparisonX (j : J) : ((Φ₂.obj K).total c).X j ⟶ Φ.obj ((K.total c).X j) :=
  (Φ₂.obj K).totalDesc (c₁₂ := c) (i₁₂ := j) (A := Φ.obj ((K.total c).X j))
    (fun i₁ i₂ h => Φ.map (K.ιTotal c i₁ i₂ j h))

@[reassoc (attr := simp)]
theorem ι_comparisonX (i₁ : I₁) (i₂ : I₂) (j : J)
    (h : ComplexShape.π c₁ c₂ c (i₁, i₂) = j) :
    (Φ₂.obj K).ιTotal c i₁ i₂ j h ≫ comparisonX Φ c K j =
      Φ.map (K.ιTotal c i₁ i₂ j h) := by
  simp only [comparisonX, HomologicalComplex₂.ι_totalDesc]

@[reassoc (attr := simp)]
theorem ιOrZero_comparisonX (i₁ : I₁) (i₂ : I₂) (j : J) :
    (Φ₂.obj K).ιTotalOrZero c i₁ i₂ j ≫ comparisonX Φ c K j =
      Φ.map (K.ιTotalOrZero c i₁ i₂ j) := by
  by_cases h : ComplexShape.π c₁ c₂ c (i₁, i₂) = j
  · rw [(Φ₂.obj K).ιTotalOrZero_eq c i₁ i₂ j h,
      K.ιTotalOrZero_eq c i₁ i₂ j h, ι_comparisonX]
  · rw [(Φ₂.obj K).ιTotalOrZero_eq_zero c i₁ i₂ j h,
      K.ιTotalOrZero_eq_zero c i₁ i₂ j h, zero_comp, Φ.map_zero]

@[reassoc]
theorem d₁_comparisonX (i₁ : I₁) (i₂ : I₂) (j : J) :
    (Φ₂.obj K).d₁ c i₁ i₂ j ≫ comparisonX Φ c K j =
      Φ.map (K.d₁ c i₁ i₂ j) := by
  by_cases h : c₁.Rel i₁ (c₁.next i₁)
  · rw [K.d₁_eq' c h i₂ j, (Φ₂.obj K).d₁_eq' c h i₂ j]
    simpa only [Linear.units_smul_comp, Category.assoc,
      ιOrZero_comparisonX, Functor.map_units_smul, Functor.map_comp]
  · rw [(Φ₂.obj K).d₁_eq_zero c i₁ i₂ j h,
      K.d₁_eq_zero c i₁ i₂ j h, zero_comp, Φ.map_zero]

@[reassoc]
theorem d₂_comparisonX (i₁ : I₁) (i₂ : I₂) (j : J) :
    (Φ₂.obj K).d₂ c i₁ i₂ j ≫ comparisonX Φ c K j =
      Φ.map (K.d₂ c i₁ i₂ j) := by
  by_cases h : c₂.Rel i₂ (c₂.next i₂)
  · rw [K.d₂_eq' c i₁ h j, (Φ₂.obj K).d₂_eq' c i₁ h j]
    simpa only [Linear.units_smul_comp, Category.assoc,
      ιOrZero_comparisonX, Functor.map_units_smul, Functor.map_comp]
  · rw [(Φ₂.obj K).d₂_eq_zero c i₁ i₂ j h,
      K.d₂_eq_zero c i₁ i₂ j h, zero_comp, Φ.map_zero]

@[reassoc]
theorem comparisonX_D₁ (j j' : J) :
    comparisonX Φ c K j ≫ Φ.map (K.D₁ c j j') =
      (Φ₂.obj K).D₁ c j j' ≫ comparisonX Φ c K j' := by
  apply HomologicalComplex₂.total.hom_ext
  intro i₁ i₂ h
  rw [ι_comparisonX_assoc, ← Φ.map_comp, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₁_assoc, d₁_comparisonX]

@[reassoc]
theorem comparisonX_D₂ (j j' : J) :
    comparisonX Φ c K j ≫ Φ.map (K.D₂ c j j') =
      (Φ₂.obj K).D₂ c j j' ≫ comparisonX Φ c K j' := by
  apply HomologicalComplex₂.total.hom_ext
  intro i₁ i₂ h
  rw [ι_comparisonX_assoc, ← Φ.map_comp, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.ι_D₂_assoc, d₂_comparisonX]

/-- The original horizontal and vertical signs give an comparison cochain map. -/
def comparison : (Φ₂.obj K).total c ⟶ (Φ.mapHomologicalComplex c).obj (K.total c) where
  f j := comparisonX Φ c K j
  comm' j j' _ := by
    change comparisonX Φ c K j ≫ Φ.map ((K.total c).d j j') =
      ((Φ₂.obj K).total c).d j j' ≫ comparisonX Φ c K j'
    rw [HomologicalComplex₂.total_d, HomologicalComplex₂.total_d,
      Φ.map_add, Preadditive.comp_add, Preadditive.add_comp,
      comparisonX_D₁, comparisonX_D₂]

@[simp]
theorem comparison_f (j : J) : (comparison Φ c K).f j = comparisonX Φ c K j := rfl

section BicomplexNaturality

variable {K} {L : HomologicalComplex₂ C c₁ c₂}
    [L.HasTotal c] [(Φ₂.obj L).HasTotal c]

/-- Bicomplex maps preserve the comparison, without an invertibility assumption. -/
@[reassoc]
theorem comparison_naturality (φ : K ⟶ L) :
    HomologicalComplex₂.total.map (Φ₂.map φ) c ≫ comparison Φ c L =
      comparison Φ c K ≫ (Φ.mapHomologicalComplex c).map
        (HomologicalComplex₂.total.map φ c) := by
  ext j i₁ i₂ h
  change (Φ₂.obj K).ιTotal c i₁ i₂ j h ≫
      ((HomologicalComplex₂.total.map (Φ₂.map φ) c).f j ≫ comparisonX Φ c L j) =
    (Φ₂.obj K).ιTotal c i₁ i₂ j h ≫
      (comparisonX Φ c K j ≫ Φ.map ((HomologicalComplex₂.total.map φ c).f j))
  rw [HomologicalComplex₂.ιTotal_map_assoc, ι_comparisonX, ι_comparisonX_assoc]
  change Φ.map ((φ.f i₁).f i₂) ≫ Φ.map (L.ιTotal c i₁ i₂ j h) =
    Φ.map (K.ιTotal c i₁ i₂ j h) ≫ Φ.map ((HomologicalComplex₂.total.map φ c).f j)
  rw [← Φ.map_comp, ← Φ.map_comp, HomologicalComplex₂.ιTotal_map]

end BicomplexNaturality

/-- Arbitrary coefficient transformations preserve the original component map. -/
@[reassoc]
theorem comparison_coefficient_naturality (Ψ : C ⥤ D) [Ψ.Additive]
    [(((Ψ.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K).HasTotal c]
    (α : Φ ⟶ Ψ) :
    HomologicalComplex₂.total.map
        (((α.mapHomologicalComplex c₂).mapHomologicalComplex c₁).app K) c ≫
      comparison Ψ c K =
    comparison Φ c K ≫ (α.mapHomologicalComplex c).app (K.total c) := by
  ext j i₁ i₂ h
  rw [HomologicalComplex₂.ιTotal_map_assoc, ι_comparisonX, ι_comparisonX_assoc]
  change α.app ((K.X i₁).X i₂) ≫ Ψ.map (K.ιTotal c i₁ i₂ j h) =
    Φ.map (K.ιTotal c i₁ i₂ j h) ≫ α.app ((K.total c).X j)
  exact (α.naturality (K.ιTotal c i₁ i₂ j h)).symm

section Flip

variable [TotalComplexShape c₂ c₁ c] [TotalComplexShapeSymmetry c₁ c₂ c]

local instance mappedFlip_hasTotal :
    (((Φ.mapHomologicalComplex c₁).mapHomologicalComplex c₂).obj K.flip).HasTotal c := by
  change (Φ₂.obj K).flip.HasTotal c
  infer_instance

/-- The canonical coefficient comparison commutes with the signed total flip. -/
@[reassoc]
theorem comparison_totalFlipIso :
    ((Φ₂.obj K).totalFlipIso c).hom ≫ comparison Φ c K =
      comparison (c₁ := c₂) (c₂ := c₁) Φ c K.flip ≫
        (Φ.mapHomologicalComplex c).map (K.totalFlipIso c).hom := by
  ext j i₂ i₁ h
  change (Φ₂.obj K).flip.ιTotal c i₂ i₁ j h ≫
      (((Φ₂.obj K).totalFlipIso c).hom.f j ≫ comparisonX Φ c K j) =
    (Φ₂.obj K).flip.ιTotal c i₂ i₁ j h ≫
      (comparisonX (c₁ := c₂) (c₂ := c₁) Φ c K.flip j ≫
        Φ.map ((K.totalFlipIso c).hom.f j))
  rw [HomologicalComplex₂.ιTotal_totalFlipIso_f_hom_assoc,
    Linear.units_smul_comp, ι_comparisonX, ι_comparisonX_assoc,
    ← Φ.map_comp, HomologicalComplex₂.ιTotal_totalFlipIso_f_hom, Φ.map_units_smul]

end Flip

end HomologicalComplex₂.CoefficientTotal
