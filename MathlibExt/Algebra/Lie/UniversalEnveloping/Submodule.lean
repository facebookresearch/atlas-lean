/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.ModuleAction
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.Algebra.Lie.Quotient

/-!
# Lie submodules and enveloping submodules

A Lie submodule is stable under every extended enveloping operator, because its actual
inclusion is equivariant. Conversely enveloping-submodule closure under scalar images and Lie
generators gives an ordinary Lie submodule. The two constructions preserve the carrier and
form an order isomorphism. Native spans, maps, kernels and ranges transport through it without
identifying scalar, Lie or coefficient carrier universes.
-/

@[expose] public section
noncomputable section

universe u v w w'

namespace LieSubmodule

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Extend a genuine Lie submodule using its actual equivariant inclusion. -/
def toEnvelopingSubmodule (S : LieSubmodule R L M) :
    letI := LieModule.universalEnvelopingModule R L M
    Submodule (UniversalEnvelopingAlgebra R L) M := by
  letI := LieModule.universalEnvelopingModule R L M
  exact
    { carrier := S
      zero_mem' := S.zero_mem
      add_mem' := S.add_mem
      smul_mem' := by
        intro a m hm
        change LieModule.universalEnvelopingAction R L M a m ∈ S
        have h := LieModuleHom.universalEnvelopingAction_map S.incl a (⟨m, hm⟩ : S)
        change (LieModule.universalEnvelopingAction R L S a (⟨m, hm⟩ : S) : M) =
          LieModule.universalEnvelopingAction R L M a m at h
        rw [← h]
        exact (LieModule.universalEnvelopingAction R L S a (⟨m, hm⟩ : S)).property }

/-- Scalar and generator closure recover a Lie submodule from the actual enveloping action. -/
def ofEnvelopingSubmodule :
    letI := LieModule.universalEnvelopingModule R L M
    Submodule (UniversalEnvelopingAlgebra R L) M → LieSubmodule R L M := by
  letI := LieModule.universalEnvelopingModule R L M
  intro S
  exact
    { carrier := S
      zero_mem' := S.zero_mem
      add_mem' := S.add_mem
      smul_mem' := by
        intro r m hm
        have h := S.smul_mem (algebraMap R (UniversalEnvelopingAlgebra R L) r) hm
        change LieModule.universalEnvelopingAction R L M
          (algebraMap R (UniversalEnvelopingAlgebra R L) r) m ∈ S at h
        simpa only [LieModule.universalEnvelopingAction_algebraMap] using h
      lie_mem := by
        intro x m hm
        have h := S.smul_mem (UniversalEnvelopingAlgebra.ι R x) hm
        change LieModule.universalEnvelopingAction R L M (UniversalEnvelopingAlgebra.ι R x) m ∈ S
          at h
        simpa only [LieModule.universalEnvelopingAction_ι] using h }

/-- Lie and enveloping submodule structures have the same carriers and order. -/
def envelopingOrderIso :
    letI := LieModule.universalEnvelopingModule R L M
    LieSubmodule R L M ≃o Submodule (UniversalEnvelopingAlgebra R L) M := by
  letI := LieModule.universalEnvelopingModule R L M
  exact
    { toFun := toEnvelopingSubmodule
      invFun := ofEnvelopingSubmodule
      left_inv := by intro S; apply SetLike.ext; intro m; rfl
      right_inv := by intro S; apply SetLike.ext; intro m; rfl
      map_rel_iff' := by intro S T; rfl }

/-- The correspondence preserves actual submodule membership. -/
theorem mem_toEnvelopingSubmodule (S : LieSubmodule R L M) (m : M) :
    letI := LieModule.universalEnvelopingModule R L M
    m ∈ toEnvelopingSubmodule S ↔ m ∈ S := Iff.rfl

/-- Generation by a set is the same for Lie submodules and extended enveloping modules. -/
theorem toEnvelopingSubmodule_lieSpan (s : Set M) :
    letI := LieModule.universalEnvelopingModule R L M
    toEnvelopingSubmodule (lieSpan R L s) =
      Submodule.span (UniversalEnvelopingAlgebra R L) s := by
  letI := LieModule.universalEnvelopingModule R L M
  apply le_antisymm
  · have h : lieSpan R L s ≤ ofEnvelopingSubmodule
        (Submodule.span (UniversalEnvelopingAlgebra R L) s) :=
      lieSpan_le.mpr (Submodule.subset_span)
    intro m hm
    exact h hm
  · apply Submodule.span_le.mpr
    exact subset_lieSpan

section Maps

variable {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- Images of coefficient maps agree under the native Lie/enveloping submodule correspondence. -/
theorem toEnvelopingSubmodule_map (f : M →ₗ⁅R,L⁆ N) (S : LieSubmodule R L M) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L N
    toEnvelopingSubmodule (S.map f) = Submodule.map
      (LieModuleHom.toUniversalEnvelopingLinearMap f) (toEnvelopingSubmodule S) := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L N
  apply SetLike.ext
  intro n
  rfl

/-- Pullbacks of coefficient maps agree under the same carrier-preserving correspondence. -/
theorem toEnvelopingSubmodule_comap (f : M →ₗ⁅R,L⁆ N) (S : LieSubmodule R L N) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L N
    toEnvelopingSubmodule (S.comap f) = Submodule.comap
      (LieModuleHom.toUniversalEnvelopingLinearMap f) (toEnvelopingSubmodule S) := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L N
  apply SetLike.ext
  intro m
  rfl

/-- Kernels are unchanged when an equivariant coefficient map becomes enveloping-linear. -/
theorem toEnvelopingSubmodule_ker (f : M →ₗ⁅R,L⁆ N) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L N
    toEnvelopingSubmodule f.ker = (LieModuleHom.toUniversalEnvelopingLinearMap f).ker := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L N
  apply SetLike.ext
  intro m
  rfl

/-- Ranges are unchanged when coefficient maps are interpreted over the enveloping algebra. -/
theorem toEnvelopingSubmodule_range (f : M →ₗ⁅R,L⁆ N) :
    letI := LieModule.universalEnvelopingModule R L M
    letI := LieModule.universalEnvelopingModule R L N
    toEnvelopingSubmodule f.range = (LieModuleHom.toUniversalEnvelopingLinearMap f).range := by
  letI := LieModule.universalEnvelopingModule R L M
  letI := LieModule.universalEnvelopingModule R L N
  apply SetLike.ext
  intro n
  rfl

end Maps

end LieSubmodule
