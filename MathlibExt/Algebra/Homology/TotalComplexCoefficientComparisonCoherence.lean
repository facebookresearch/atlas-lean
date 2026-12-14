/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalComplexCoefficientComparison

/-!
# Identity and composition of the canonical total coefficient map

The coproduct comparison is the identity for the identity coefficient
functor. For a composite it is the comparison for Ψ on ΦK followed by Ψ's
image of the comparison for Φ, with the original total inclusions.
The three specified totals and their original summand inclusions are retained;
the coefficient comparison satisfies identity and composition under additivity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v u' v' u'' v'' w₁ w₂ w

namespace HomologicalComplex₂.CoefficientTotal

variable {C : Type u} [Category.{v} C] [Preadditive C]
    {I₁ : Type w₁} {I₂ : Type w₂} {J : Type w}
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
    [TotalComplexShape c₁ c₂ c] [DecidableEq J]
    (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c]

/-- The native identity coefficient functor gives the identity total map. -/
@[simp]
theorem comparison_id : comparison (𝟭 C) c K = 𝟙 (K.total c) := by
  ext j i₁ i₂ h
  change K.ιTotal c i₁ i₂ j h ≫ comparisonX (𝟭 C) c K j =
    K.ιTotal c i₁ i₂ j h ≫ 𝟙 ((K.total c).X j)
  rw [ι_comparisonX, Functor.id_map, Category.comp_id]

/-- The coefficient comparison for the identity functor is invertible. -/
theorem comparison_id_isIso : IsIso (comparison (𝟭 C) c K) := by
  rw [comparison_id]
  infer_instance

variable {D : Type u'} [Category.{v'} D] [Preadditive D]
    {E : Type u''} [Category.{v''} E] [Preadditive E]
    (Φ : C ⥤ D) [Φ.Additive] (Ψ : D ⥤ E) [Ψ.Additive]

local notation "Φ₂" => (Φ.mapHomologicalComplex c₂).mapHomologicalComplex c₁
local notation "Ψ₂" => (Ψ.mapHomologicalComplex c₂).mapHomologicalComplex c₁

variable [(Φ₂.obj K).HasTotal c] [(Ψ₂.obj (Φ₂.obj K)).HasTotal c]

local instance compositeMapped_hasTotal :
    ((((Φ ⋙ Ψ).mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K).HasTotal c := by
  change (Ψ₂.obj (Φ₂.obj K)).HasTotal c
  infer_instance

/-- The composite coefficient comparison is the same two original cochain maps. -/
@[reassoc]
theorem comparison_comp :
    comparison (Φ ⋙ Ψ) c K =
      comparison Ψ c (Φ₂.obj K) ≫
        (Ψ.mapHomologicalComplex c).map (comparison Φ c K) := by
  ext j i₁ i₂ h
  change (Ψ₂.obj (Φ₂.obj K)).ιTotal c i₁ i₂ j h ≫
      comparisonX (Φ ⋙ Ψ) c K j =
    (Ψ₂.obj (Φ₂.obj K)).ιTotal c i₁ i₂ j h ≫
      (comparisonX Ψ c (Φ₂.obj K) j ≫ Ψ.map (comparisonX Φ c K j))
  rw [ι_comparisonX, ι_comparisonX_assoc, ← Ψ.map_comp, ι_comparisonX]

end HomologicalComplex₂.CoefficientTotal
