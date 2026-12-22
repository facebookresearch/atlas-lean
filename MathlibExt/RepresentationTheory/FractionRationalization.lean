/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FractionRationalizationExact
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.RepresentationTheory.Stabilizer
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Equivariant rationalization and open stabilizers

The group action on `M` induces actions on its tensor rationalization, torsion
submodule, torsion quotient and rationalization cokernel. The inclusions and
quotient maps are equivariant. Open stabilizers pass to these representations
through subobjects, quotients and finite tensor sums.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe uR uK v w

namespace Representation.FractionRationalization

variable {R : Type uR} [CommRing R] {K : Type uK} [CommRing K]
  [Algebra R K] [IsFractionRing R K]
  {G : Type v} [Group G]
  {M : Type (max uK w)} [AddCommGroup M] [Module R M]
  (ρ : Representation R G M)

/-- The tensor action, trivial on `K` and induced by the action on `M`. -/
def rationalRepresentation : Representation R G (K ⊗[R] M) :=
  (Representation.trivial R G K).tprod ρ

/-- Each fixed tensor coefficient defines an intertwining map. -/
def tmulMap (a : K) : ρ.IntertwiningMap (rationalRepresentation (K := K) ρ) where
  toLinearMap := TensorProduct.mk R K M a
  isIntertwining' g := by
    ext m
    change a ⊗ₜ[R] (ρ g m) =
      TensorProduct.map (LinearMap.id : K →ₗ[R] K) (ρ g) (a ⊗ₜ[R] m)
    rw [TensorProduct.map_tmul]

/-- The torsion submodule is stable under the group action. -/
def torsionSubrepresentation : Subrepresentation ρ where
  toSubmodule := Submodule.torsion R M
  apply_mem_toSubmodule g {m} hm := by
    have hm0 : ModuleCat.FractionRationalization.map (R := R) (K := K) M m = 0 := by
      change m ∈ LinearMap.ker (ModuleCat.FractionRationalization.map (R := R) (K := K) M)
      rw [ModuleCat.FractionRationalization.ker_map]
      exact hm
    have hm0' : tmulMap (K := K) ρ 1 m = 0 := hm0
    rw [← ModuleCat.FractionRationalization.ker_map (M := M) (K := K)]
    change (tmulMap (K := K) ρ 1) (ρ g m) = 0
    rw [(tmulMap (K := K) ρ 1).isIntertwining g m, hm0', map_zero]

/-- The equivariant torsion inclusion. -/
def torsionInclusion : (torsionSubrepresentation (K := K) ρ).toRepresentation.IntertwiningMap ρ where
  toLinearMap := (Submodule.torsion R M).subtype
  isIntertwining' g := by ext m; rfl

/-- The quotient action on `M/torsion`. -/
def torsionQuotientRepresentation : Representation R G (M ⧸ Submodule.torsion R M) :=
  (torsionSubrepresentation (K := K) ρ).quotient

/-- The equivariant torsion quotient projection. -/
def torsionProjection : ρ.IntertwiningMap (torsionQuotientRepresentation (K := K) ρ) where
  toLinearMap := (Submodule.torsion R M).mkQ
  isIntertwining' g := by ext m; rfl

/-- The range of rationalization is stable under the tensor action. -/
def rangeSubrepresentation : Subrepresentation (rationalRepresentation (K := K) ρ) where
  toSubmodule := LinearMap.range (ModuleCat.FractionRationalization.map (R := R) (K := K) M)
  apply_mem_toSubmodule g {x} hx := by
    rcases hx with ⟨m, rfl⟩
    exact ⟨ρ g m, (tmulMap (K := K) ρ 1).isIntertwining g m⟩

/-- The quotient action on the rationalization cokernel. -/
def cokernelRepresentation : Representation R G
    ((K ⊗[R] M) ⧸ LinearMap.range (ModuleCat.FractionRationalization.map (R := R) (K := K) M)) :=
  (rangeSubrepresentation (K := K) ρ).quotient

/-- The equivariant embedding of the torsion quotient. -/
def reducedMap : (torsionQuotientRepresentation (K := K) ρ).IntertwiningMap
    (rationalRepresentation (K := K) ρ) where
  toLinearMap := ModuleCat.FractionRationalization.reducedMap (R := R) (K := K) M
  isIntertwining' g := by
    ext x
    refine Submodule.Quotient.induction_on x ?_
    intro m
    change (tmulMap (K := K) ρ 1) (ρ g m) =
      rationalRepresentation (K := K) ρ g ((tmulMap (K := K) ρ 1) m)
    exact (tmulMap (K := K) ρ 1).isIntertwining g m

/-- The equivariant rationalization cokernel projection. -/
def cokernelProjection : (rationalRepresentation (K := K) ρ).IntertwiningMap
    (cokernelRepresentation (K := K) ρ) where
  toLinearMap := (LinearMap.range
    (ModuleCat.FractionRationalization.map (R := R) (K := K) M)).mkQ
  isIntertwining' g := by ext x; rfl

section OpenStabilizers

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Surjective equivariant maps preserve open stabilizers. -/
theorem openStabilizers_of_surjective
    {N : Type*} [AddCommGroup N] [Module R N] {σ : Representation R G N}
    (f : ρ.IntertwiningMap σ) (hf : Function.Surjective f)
    (hρ : ∀ m, IsOpen (ρ.stabilizer m : Set G)) :
    ∀ n, IsOpen (σ.stabilizer n : Set G) := by
  intro n
  obtain ⟨m, rfl⟩ := hf n
  exact Subgroup.isOpen_mono (f.stabilizer_le m) (hρ m)

/-- Injective equivariant maps identify stabilizers with those of their images. -/
theorem openStabilizers_of_injective
    {N : Type*} [AddCommGroup N] [Module R N] {σ : Representation R G N}
    (f : σ.IntertwiningMap ρ) (hf : Function.Injective f)
    (hρ : ∀ m, IsOpen (ρ.stabilizer m : Set G)) :
    ∀ n, IsOpen (σ.stabilizer n : Set G) := by
  intro n
  have h : σ.stabilizer n = ρ.stabilizer (f n) := by
    apply le_antisymm (f.stabilizer_le n)
    intro g hg
    exact hf ((f.isIntertwining g n).trans hg)
  rw [h]
  exact hρ (f n)

/-- Open stabilizers pass to tensor rationalization through finite tensor sums. -/
theorem rationalRepresentation_openStabilizers
    (hρ : ∀ m, IsOpen (ρ.stabilizer m : Set G)) :
    ∀ x, IsOpen ((rationalRepresentation (K := K) ρ).stabilizer x : Set G) := by
  intro x
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a m
    exact Subgroup.isOpen_mono ((tmulMap (K := K) ρ a).stabilizer_le m) (hρ m)
  · intro x y hx hy
    exact Subgroup.isOpen_mono
      (Representation.le_stabilizer_add (rationalRepresentation (K := K) ρ) x y) (hx.inter hy)

/-- The torsion subrepresentation has open stabilizers. -/
theorem torsionSubrepresentation_openStabilizers
    (hρ : ∀ m, IsOpen (ρ.stabilizer m : Set G)) :
    ∀ x, IsOpen (((torsionSubrepresentation (K := K) ρ).toRepresentation).stabilizer x : Set G) :=
  openStabilizers_of_injective ρ (torsionInclusion (K := K) ρ) Subtype.val_injective hρ

/-- The torsion quotient has open stabilizers. -/
theorem torsionQuotientRepresentation_openStabilizers
    (hρ : ∀ m, IsOpen (ρ.stabilizer m : Set G)) :
    ∀ x, IsOpen ((torsionQuotientRepresentation (K := K) ρ).stabilizer x : Set G) :=
  openStabilizers_of_surjective ρ (torsionProjection (K := K) ρ)
    (Submodule.torsion R M).mkQ_surjective hρ

/-- The rationalization cokernel has open stabilizers. -/
theorem cokernelRepresentation_openStabilizers
    (hρ : ∀ m, IsOpen (ρ.stabilizer m : Set G)) :
    ∀ x, IsOpen ((cokernelRepresentation (K := K) ρ).stabilizer x : Set G) :=
  openStabilizers_of_surjective (rationalRepresentation (K := K) ρ)
    (cokernelProjection (K := K) ρ)
    (LinearMap.range (ModuleCat.FractionRationalization.map (R := R) (K := K) M)).mkQ_surjective
    (rationalRepresentation_openStabilizers (K := K) ρ hρ)

end OpenStabilizers

end Representation.FractionRationalization
