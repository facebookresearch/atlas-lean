/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ExactLimitDerivedUnits
public import MathlibExt.Algebra.Homology.SequentialMilnorSplit

/-!
# Original unbounded Rlim units from literal degreewise transition sections

Actual sections of the original complex-tower bonds make its native
product difference epimorphic. The existing strict-holim quasi-isomorphism
and original unbounded unit criterion therefore compute the original
Rlim unit without boundedness or K-injectivity as an input.

Additive coefficients preserve those same actual sections. For exact
coefficients both original composed units then compute the original
system complex. This consumes the native difference, cone and derived
unit engines; it does not construct a new model or assume an output
quasi-isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialSplitRlimUnits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits

variable (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
  (s : SequentialDegreeSections (InverseSystemInjectiveModels.tower I))
  (hs : ∀ (q : ℤ) (n : ℕ), s q n ≫
    ((InverseSystemInjectiveModels.tower I).map (homOfLE (Nat.le_succ n)).op).f q = 𝟙 _)

/-- Actual original sections earn the original strict comparison QI. -/
theorem comparison_quasiIso : QuasiIso (InverseSystemInjectiveModels.comparison I) := by
  haveI := epi_sequentialDifference_of_degree_sections (InverseSystemInjectiveModels.tower I) s hs
  haveI := SequentialStrictHolimComparison.quasiIso_of_epi
    (InverseSystemInjectiveModels.tower I) inferInstance
  dsimp only [InverseSystemInjectiveModels.comparison]
  infer_instance

theorem unit_isIso : IsIso (AbelianInverseSystemDerivedLimit.unit I) :=
  (AbelianInverseSystemDerivedLimit.unit_isIso_iff_comparison I).mpr (comparison_quasiIso I s hs)

variable {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)] (F : C ⥤ D) [F.Additive]

/-- These are coefficient images of the original sections, rather than
newly chosen or assumed sections of the output system. -/
def mappedSections : SequentialDegreeSections
    (InverseSystemInjectiveModels.tower ((AbelianInverseSystemCoefficients.complexes F).obj I)) :=
  fun q n => F.map (s q n)

theorem mappedSections_id (q : ℤ) (n : ℕ) :
    mappedSections I s F q n ≫
      ((InverseSystemInjectiveModels.tower ((AbelianInverseSystemCoefficients.complexes F).obj I))
        .map (homOfLE (Nat.le_succ n)).op).f q = 𝟙 _ := by
  change F.map (s q n) ≫
    F.map (((InverseSystemInjectiveModels.tower I).map (homOfLE (Nat.le_succ n)).op).f q) = _
  rw [← F.map_comp, hs, F.map_id]

theorem mapped_unit_isIso : IsIso (AbelianInverseSystemDerivedLimit.unit
    ((AbelianInverseSystemCoefficients.complexes F).obj I)) :=
  unit_isIso _ (mappedSections I s F) (mappedSections_id I s hs F)

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem leftUnit_isIso : IsIso ((ExactLimitDerivedUnits.leftUnit F).app I) := by
  haveI := unit_isIso I s hs
  rw [ExactLimitDerivedUnits.leftUnit_app]
  infer_instance

theorem rightUnit_isIso : IsIso ((ExactLimitDerivedUnits.rightUnit F).app I) := by
  haveI := mapped_unit_isIso I s hs F
  rw [ExactLimitDerivedUnits.rightUnit_app]
  infer_instance

end CochainComplex.SequentialSplitRlimUnits
