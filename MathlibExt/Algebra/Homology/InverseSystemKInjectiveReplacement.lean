/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.InverseSystemAcyclicComputations
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Actual unbounded K-injective system replacement computations

An actual replacement consists of a cochain map to a termwise injective,
K-injective complex of inverse systems, with that map a quasi-isomorphism.
For a K-injective source, the native unbounded K-injective theorem makes the
original replacement map a homotopy equivalence. Strict limit preserves this
homotopy equivalence, while exact countable products make native holim preserve
the quasi-isomorphism. The original comparison square then earns computation
for the source, with no lower bound or desired computation isomorphism input.

The supplied native bounded right resolutions give actual examples of these
replacement records. General unbounded replacement existence is kept separate
from this computation theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.InverseSystemKInjectiveReplacement

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [EnoughInjectives C] [HasCountableProducts (CochainComplex C ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]
  [HasDerivedCategory C] [HasDerivedCategory (ℕᵒᵖ ⥤ C)]

local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

/-- Actual unbounded cochain replacement data in the inverse-system category. -/
structure Replacement (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) where
  X : CochainComplex (ℕᵒᵖ ⥤ C) ℤ
  w : I ⟶ X
  injective : ∀ i : ℤ, Injective (X.X i)
  isKInjective : X.IsKInjective
  quasiIso : QuasiIso w

instance replacement_injective {I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (r : Replacement I) (i : ℤ) :
    Injective (r.X.X i) := r.injective i

instance replacement_isKInjective {I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (r : Replacement I) :
    r.X.IsKInjective := r.isKInjective

instance replacement_quasiIso {I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (r : Replacement I) :
    QuasiIso r.w := r.quasiIso

/-- The native K-injective theorem applies to this actual unbounded unit map. -/
theorem unit_homotopyEquivalence (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective]
    (r : Replacement I) : HomologicalComplex.homotopyEquivalences (ℕᵒᵖ ⥤ C) (ComplexShape.up ℤ) r.w :=
  (CochainComplex.IsKInjective.quasiIso_iff r.w).mp r.quasiIso

/-- Actual strict limit preserves that native homotopy equivalence. -/
theorem strict_unit_quasiIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective]
    (r : Replacement I) :
    QuasiIso (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map r.w) :=
  homotopyEquivalences_le_quasiIso C (ComplexShape.up ℤ) _
    ((lim (J := ℕᵒᵖ) (C := C)).homotopyEquivalences_mapHomologicalComplex_map
      r.w (unit_homotopyEquivalence I r))

/-- The actual replacement square earns strict-limit/holim computation on
unbounded K-injective sources with actual replacement data. -/
theorem comparison_quasiIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective]
    (r : Replacement I) : QuasiIso (InverseSystemInjectiveModels.comparison I) := by
  haveI := strict_unit_quasiIso I r
  haveI := InverseSystemHolimPlus.systemHolimMap_quasiIso r.w
  haveI := InverseSystemInjectiveModels.comparison_quasiIso_of_injective r.X
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hn := congrArg (fun f => homologyMap f i)
    (InverseSystemInjectiveModels.comparison_naturality r.w)
  simp only [homologyMap_comp] at hn
  have he : homologyMap (InverseSystemInjectiveModels.comparison I) i =
      homologyMap (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map r.w) i ≫
      homologyMap (InverseSystemInjectiveModels.comparison r.X) i ≫
      inv (homologyMap (sequentialHomotopyLimitMap (InverseSystemInjectiveModels.towerMap r.w)) i) := by
    apply (cancel_mono (homologyMap (sequentialHomotopyLimitMap
      (InverseSystemInjectiveModels.towerMap r.w)) i)).1
    calc
      _ = homologyMap (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map r.w) i ≫
          homologyMap (InverseSystemInjectiveModels.comparison r.X) i := hn.symm
      _ = _ := by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [he]
  infer_instance

/-- Its canonical cohomology comparison is earned from that actual unit square. -/
def homologyIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective] (r : Replacement I) (i : ℤ) :
    (InverseSystemInjectiveModels.strict I).homology i ≅
      (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I)).homology i := by
  haveI := comparison_quasiIso I r
  exact asIso (homologyMap (InverseSystemInjectiveModels.comparison I) i)

@[simp]
theorem homologyIso_hom (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective]
    (r : Replacement I) (i : ℤ) :
    (homologyIso I r i).hom = homologyMap (InverseSystemInjectiveModels.comparison I) i := rfl

/-- Native bounded right resolutions supply literal examples of the same
replacement data; no unbounded existence theorem is inferred from them. -/
def ofBounded (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) : Replacement K.obj where
  X := (InverseSystemAcyclicComputations.model K).obj
  w := (InverseSystemAcyclicComputations.toModel K).hom
  injective i := inferInstance
  isKInjective := inferInstance
  quasiIso := InverseSystemAcyclicComputations.toModel_quasiIso K

/-- Homotopic actual model lifts give the same strict-limit cohomology map. -/
theorem strict_model_map_homotopy {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (r : Replacement I)
    (s : Replacement J) {a b : r.X ⟶ s.X} (h : Homotopy a b) (i : ℤ) :
    homologyMap (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map a) i =
      homologyMap (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map b) i :=
  ((lim (J := ℕᵒᵖ) (C := C)).mapHomotopy h).homologyMap_eq i

end CochainComplex.InverseSystemKInjectiveReplacement
