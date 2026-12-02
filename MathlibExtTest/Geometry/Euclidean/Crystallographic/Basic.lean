/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for crystallographic groups

These examples show that the translations by `ℤ²` form a discrete, crystallographic group of
plane isometries, that a discrete group of plane isometries containing the translations by the
standard basis vectors is crystallographic, and derive for a crystallographic group in the plane:
finite index of its translations, a translation lattice of rank `2`, a finite point group, and a
compact orbit space.
-/

@[expose] public section

open AffineIsometryEquiv

namespace MathlibExtTest.Geometry.Euclidean.Crystallographic.Basic

local notation "E²" => EuclideanSpace ℝ (Fin 2)

-- A discrete group of plane isometries containing the translations by the standard basis vectors
-- is crystallographic.
example (Γ : Subgroup (E² ≃ᵃⁱ[ℝ] E²)) [DiscreteTopology Γ]
    (h : ∀ i, constVAdd ℝ E² (EuclideanSpace.basisFun (Fin 2) ℝ i) ∈ Γ) :
    IsCrystallographic Γ := by
  refine isCrystallographic_of_span_eq_top (eq_top_iff.2 ?_)
  rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span (by simpa using h i)

/-- The integer lattice `ℤ²` in the plane. -/
noncomputable abbrev intLattice : Submodule ℤ E² :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)

/-- The group of translations by vectors of `ℤ²`. -/
noncomputable abbrev intTranslations : Subgroup (E² ≃ᵃⁱ[ℝ] E²) :=
  (AddSubgroup.toSubgroup intLattice.toAddSubgroup).map (constVAddHom E²)

theorem mem_intTranslations {f : E² ≃ᵃⁱ[ℝ] E²} :
    f ∈ intTranslations ↔ ∃ v ∈ intLattice, constVAdd ℝ E² v = f :=
  ⟨fun ⟨x, hx, hxf⟩ ↦ ⟨x.toAdd, hx, hxf⟩, fun ⟨v, hv, hvf⟩ ↦ ⟨Multiplicative.ofAdd v, hv, hvf⟩⟩

-- The translations by `ℤ²` form a discrete group.
instance : DiscreteTopology intTranslations := by
  rw [discreteTopology_iff_finite_dist_le]
  intro x r
  have hfin : (Metric.closedBall (0 : E²) r ∩ (intLattice : Set E²)).Finite :=
    ZSpan.setFinite_inter _ Metric.isBounded_closedBall
  refine (hfin.image (constVAdd ℝ E²)).subset ?_
  rintro f ⟨hf, hfr⟩
  obtain ⟨v, hv, rfl⟩ := mem_intTranslations.1 hf
  refine ⟨v, ⟨?_, hv⟩, rfl⟩
  simpa [dist_eq_norm] using hfr

-- The translations by `ℤ²` form a crystallographic group.
example : IsCrystallographic intTranslations := by
  refine isCrystallographic_of_span_eq_top (eq_top_iff.2 ?_)
  rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine Submodule.subset_span (mem_translationLattice.2 (mem_intTranslations.2 ⟨_, ?_, rfl⟩))
  exact Submodule.subset_span ⟨i, by simp⟩

variable (Γ : Subgroup (E² ≃ᵃⁱ[ℝ] E²)) (hΓ : IsCrystallographic Γ)
include hΓ

-- The translations have finite index.
example : ((translationSubgroup Γ).subgroupOf Γ).FiniteIndex :=
  hΓ.finiteIndex_translationSubgroup

-- The translation lattice has rank `2`.
example : Module.finrank ℤ (translationLattice Γ) = 2 := by
  rw [hΓ.finrank_eq, finrank_euclideanSpace_fin]

-- The point group is finite.
example : Finite (pointGroup Γ) :=
  hΓ.finite_pointGroup

-- The orbit space is compact.
example : CompactSpace (MulAction.orbitRel.Quotient Γ E²) :=
  (isCrystallographic_iff_compactSpace.1 hΓ).2

-- Equivalent characterization: discrete with spanning translation lattice.
example : DiscreteTopology Γ ∧ Submodule.span ℝ (translationLattice Γ : Set E²) = ⊤ :=
  isCrystallographic_iff.1 hΓ

end MathlibExtTest.Geometry.Euclidean.Crystallographic.Basic
