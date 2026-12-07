/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialLimitHomotopyLimitComparison
public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitCoefficients
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Coefficient naturality of the canonical completion comparison

An additive coefficient functor has its native limit-post map and its
constructed shifted-cone product comparison. They preserve the actual
limit-to-holim map without an exactness or product-preservation hypothesis.
Preservation of the particular tower limit and its particular tower product
earns the corresponding two isomorphisms. Restriction of scalars supplies
these hypotheses from its native limit preservation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC uD vD uR uS w

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts (CochainComplex C ℤ)]
  [HasCountableProducts (CochainComplex D ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex D ℤ)]
  (Φ : C ⥤ D) [Φ.Additive] (A : ℕᵒᵖ ⥤ CochainComplex C ℤ)

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)
local notation "FA" => A ⋙ F

/-- The native coefficient limit-post map retains the actual product comparison. -/
@[reassoc]
theorem sequentialLimitPost_toProduct :
    limit.post A F ≫ sequentialLimitToProduct FA =
      F.map (sequentialLimitToProduct A) ≫
        piComparison F (fun k : ℕ => A.obj (op k)) := by
  apply Pi.hom_ext
  intro k
  simp only [Category.assoc, sequentialLimitToProduct_π,
    limit.post_π, piComparison_π, ← F.map_comp, sequentialLimitToProduct_π]

/-- The actual shifted-cone coefficient map preserves the first native projection. -/
@[reassoc]
theorem sequentialHomotopyLimitCoefficientMap_first (n : ℤ) :
    (sequentialHomotopyLimitCoefficientMap Φ A).f n ≫
        sequentialHomotopyLimitFirst FA n =
      Φ.map (sequentialHomotopyLimitFirst A n) ≫
        (piComparison F (fun k : ℕ => A.obj (op k))).f n := by
  simp only [sequentialHomotopyLimitCoefficientMap, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f, Category.id_comp,
    CochainComplex.shiftFunctor_map_f']
  exact sequentialHomotopyLimitConeCoefficientMap_first Φ A (n - 1) n (by omega)

/-- Its second native projection has the original preceding-degree product comparison. -/
@[reassoc]
theorem sequentialHomotopyLimitCoefficientMap_second (n : ℤ) :
    (sequentialHomotopyLimitCoefficientMap Φ A).f n ≫
        sequentialHomotopyLimitSecond FA n =
      Φ.map (sequentialHomotopyLimitSecond A n) ≫
        (piComparison F (fun k : ℕ => A.obj (op k))).f (n - 1) := by
  simp only [sequentialHomotopyLimitCoefficientMap, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f, Category.id_comp,
    CochainComplex.shiftFunctor_map_f']
  exact sequentialHomotopyLimitConeCoefficientMap_second Φ A (n - 1)

/-- The two canonical coefficient comparisons commute with the actual completion map.
No invertibility of either coefficient comparison is used. -/
@[reassoc]
theorem sequentialLimitToHomotopyLimit_coefficient :
    F.map (sequentialLimitToHomotopyLimit A) ≫
        sequentialHomotopyLimitCoefficientMap Φ A =
      limit.post A F ≫ sequentialLimitToHomotopyLimit FA := by
  apply HomologicalComplex.hom_ext
  intro n
  apply (mappingCone.ext_to_iff (sequentialDifference FA) (n - 1) n (by omega) _ _).2
  constructor
  · simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      Category.assoc]
    rw [sequentialHomotopyLimitCoefficientMap_first, ← Category.assoc,
      ← Φ.map_comp, sequentialLimitToHomotopyLimit_first,
      Category.assoc, sequentialLimitToHomotopyLimit_first]
    have h := congrArg (fun g => g.f n) (sequentialLimitPost_toProduct Φ A)
    simpa only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] using h.symm
  · simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      Category.assoc]
    rw [sequentialHomotopyLimitCoefficientMap_second, ← Category.assoc,
      ← Φ.map_comp, sequentialLimitToHomotopyLimit_second, Φ.map_zero, zero_comp,
      sequentialLimitToHomotopyLimit_second, comp_zero]

variable [PreservesLimit A F]
  [PreservesLimit (Discrete.functor (fun k : ℕ => A.obj (op k))) F]

/-- Preservation of the actual tower limit earns the native limit coefficient isomorphism. -/
def sequentialLimitCoefficientIso :
    F.obj (limit A) ≅ limit FA :=
  preservesLimitIso F A

/-- Its forward map is the native limit-post map used by the unqualified square. -/
theorem sequentialLimitCoefficientIso_hom :
    (sequentialLimitCoefficientIso Φ A).hom = limit.post A F := by
  apply limit.hom_ext
  intro k
  simp [sequentialLimitCoefficientIso, limit.post_π]

/-- The earned limit and product-preserving holim isomorphisms retain the
same actual coefficient completion square. -/
@[reassoc]
theorem sequentialLimitToHomotopyLimit_coefficient_isos :
    F.map (sequentialLimitToHomotopyLimit A) ≫
        (sequentialHomotopyLimitCoefficientIso Φ A).hom =
      (sequentialLimitCoefficientIso Φ A).hom ≫
        sequentialLimitToHomotopyLimit FA := by
  rw [sequentialLimitCoefficientIso_hom, sequentialHomotopyLimitCoefficientIso_hom]
  exact sequentialLimitToHomotopyLimit_coefficient Φ A

/-- The inverse coefficient comparisons give the same actual square in reverse. -/
@[reassoc]
theorem sequentialLimitToHomotopyLimit_coefficient_inverse :
    (sequentialLimitCoefficientIso Φ A).inv ≫
        F.map (sequentialLimitToHomotopyLimit A) =
      sequentialLimitToHomotopyLimit FA ≫
        (sequentialHomotopyLimitCoefficientIso Φ A).inv := by
  apply (cancel_epi (sequentialLimitCoefficientIso Φ A).hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp,
    ← sequentialLimitToHomotopyLimit_coefficient_isos, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end CochainComplex
