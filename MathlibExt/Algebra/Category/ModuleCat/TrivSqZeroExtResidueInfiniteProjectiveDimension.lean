/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.TrivSqZeroExtYonedaPowers
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

/-!
# Infinite projective dimension of the original dual-number residue

Every power of the same native degree-one unit is nonzero. A finite native
projective-dimension bound would force one of these genuine Ext classes to
vanish, contradicting its original coefficient readout.

The result holds for the actual native universe-lifted residue in every
independent carrier universe. Native module projective-dimension invariance
under `ULift.moduleEquiv` gives the same conclusion for the original small
residue module. No field or Noetherian hypothesis is imposed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w u v

namespace ModuleCat.TrivSqZeroExtPeriodic

variable (k : Type u) [CommRing k] [Nontrivial k]

local notation "C" => ModuleCat.{max u v} (TrivSqZeroExt k k)
local notation "A" => residueULift.{u, v} k

/-- The nonzero native power contradicts every finite Ext-vanishing bound. -/
theorem residueULift_not_hasProjectiveDimensionLT (n : ℕ) :
    ¬ HasProjectiveDimensionLT A n := by
  letI : HasExt.{max u v} C := CategoryTheory.hasExt_of_enoughProjectives C
  intro h
  letI := h
  exact yonedaUnitPower_ne_zero k n
    ((yonedaUnitPower.{max u v, u, v} k n).eq_zero_of_hasProjectiveDimensionLT n (le_refl n))

/-- The actual lifted residue has infinite native projective dimension in every carrier universe. -/
theorem residueULift_projectiveDimension_top : projectiveDimension A = ⊤ := by
  by_contra h
  obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff A).1 h
  exact residueULift_not_hasProjectiveDimensionLT k (n + 1) hn

/-- The original small quotient module has the same infinite dimension by native linear transport. -/
theorem residue_projectiveDimension_top : projectiveDimension (residue k) = ⊤ := by
  have h := ModuleCat.projectiveDimension_eq_of_linearEquiv
    (ULift.moduleEquiv : residueULift.{u, 0} k ≃ₗ[TrivSqZeroExt k k] residue k)
  rw [← h]
  exact residueULift_projectiveDimension_top.{u, 0} k

end ModuleCat.TrivSqZeroExtPeriodic
