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
# Infinite projective dimension of the dual-number residue

For a nontrivial commutative ring `k`, every power of the degree-one residue unit is
nonzero. A finite projective-dimension bound would force one of these Ext classes to
vanish.

The lifted residue of `TrivSqZeroExt k k` therefore has infinite projective dimension in
every carrier universe. Invariance under `ULift.moduleEquiv` gives the same conclusion for
the residue module in its initial universe.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w u v

namespace ModuleCat.TrivSqZeroExtPeriodic

variable (k : Type u) [CommRing k] [Nontrivial k]

local notation "C" => ModuleCat.{max u v} (TrivSqZeroExt k k)
local notation "A" => residueULift.{u, v} k

/-- Nonvanishing of unit powers excludes every finite Ext-vanishing bound for the lifted residue. -/
theorem residueULift_not_hasProjectiveDimensionLT (n : ℕ) :
    ¬ HasProjectiveDimensionLT A n := by
  letI : HasExt.{max u v} C := CategoryTheory.hasExt_of_enoughProjectives C
  intro h
  letI := h
  exact yonedaUnitPower_ne_zero k n
    ((yonedaUnitPower.{max u v, u, v} k n).eq_zero_of_hasProjectiveDimensionLT n (le_refl n))

/-- Over a nontrivial commutative ring, the lifted residue has infinite projective dimension. -/
theorem residueULift_projectiveDimension_top : projectiveDimension A = ⊤ := by
  by_contra h
  obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff A).1 h
  exact residueULift_not_hasProjectiveDimensionLT k (n + 1) hn

/-- Over a nontrivial commutative ring, the residue module in its initial universe has infinite
projective dimension. -/
theorem residue_projectiveDimension_top : projectiveDimension (residue k) = ⊤ := by
  have h := ModuleCat.projectiveDimension_eq_of_linearEquiv
    (ULift.moduleEquiv : residueULift.{u, 0} k ≃ₗ[TrivSqZeroExt k k] residue k)
  rw [← h]
  exact residueULift_projectiveDimension_top.{u, 0} k

end ModuleCat.TrivSqZeroExtPeriodic
