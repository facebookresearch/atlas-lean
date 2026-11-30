/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.Coinvariants
public import MathlibExt.Algebra.Lie.UniversalEnveloping.Invariants
public import MathlibExt.Algebra.Lie.UniversalEnveloping.QuotientNaturality

/-!
# Enveloping actions on Lie coinvariants

Every actual enveloping operator acts on the coinvariant quotient by its augmentation. The
native action submodule is precisely the ground-linear span of the augmentation differences
a(m) - epsilon(a)m. These identities hold for every operator, including the unit, and explain
why Lie generators kill quotient classes while the unit preserves a nonzero class.
-/

@[expose] public section
noncomputable section

universe u v v' w w'

namespace LieModule

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Every enveloping operator acts on every coinvariant vector by its scalar augmentation. -/
theorem coinvariantAction_eq_augmentation (a : UniversalEnvelopingAlgebra R L)
    (q : Coinvariants R L M) :
    universalEnvelopingAction R L (Coinvariants R L M) a q =
      (UniversalEnvelopingAlgebra.augmentation R L a) • q := by
  apply action_eq_augmentation_of_invariant R L
  apply (mem_maxTrivSubmodule R L (Coinvariants R L M) q).mpr
  intro x
  exact trivial_lie_zero L (Coinvariants R L M) x q

/-- The complete coinvariant representation factors through the actual scalar augmentation. -/
theorem coinvariantRepresentation_eq_augmentation :
    universalEnvelopingAction R L (Coinvariants R L M) =
      (Algebra.ofId R (Module.End R (Coinvariants R L M))).comp
        (UniversalEnvelopingAlgebra.augmentation R L) := by
  apply AlgHom.ext
  intro a
  apply LinearMap.ext
  intro q
  change universalEnvelopingAction R L (Coinvariants R L M) a q =
    (UniversalEnvelopingAlgebra.augmentation R L a) • q
  exact coinvariantAction_eq_augmentation R L a q

/-- Actual coefficient projection carries an enveloping operator to its augmented scalar. -/
theorem coinvariantProjection_action (a : UniversalEnvelopingAlgebra R L) (m : M) :
    coinvariantProjection R L M (universalEnvelopingAction R L M a m) =
      (UniversalEnvelopingAlgebra.augmentation R L a) • coinvariantProjection R L M m := by
  calc
    coinvariantProjection R L M (universalEnvelopingAction R L M a m) =
        universalEnvelopingAction R L (Coinvariants R L M) a
          (coinvariantProjection R L M m) :=
      LieModuleHom.universalEnvelopingAction_map (coinvariantProjection R L M) a m
    _ = (UniversalEnvelopingAlgebra.augmentation R L a) •
        coinvariantProjection R L M m := coinvariantAction_eq_augmentation R L a _

/-- Every augmentation difference lies in the actual native Lie action submodule. -/
theorem augmentationDifference_mem_actionSubmodule
    (a : UniversalEnvelopingAlgebra R L) (m : M) :
    universalEnvelopingAction R L M a m -
        (UniversalEnvelopingAlgebra.augmentation R L a) • m ∈
      ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆ := by
  apply (coinvariantProjection_eq_zero R L M _).mp
  rw [map_sub, map_smul, coinvariantProjection_action, sub_self]

/-- The native Lie action submodule is the span of actual augmentation differences. -/
theorem actionSubmodule_eq_span_augmentationDifferences :
    (⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆ : LieSubmodule R L M).toSubmodule =
      Submodule.span R {d : M | ∃ (a : UniversalEnvelopingAlgebra R L) (m : M),
        d = universalEnvelopingAction R L M a m -
          (UniversalEnvelopingAlgebra.augmentation R L a) • m} := by
  apply le_antisymm
  · rw [LieSubmodule.lieIdeal_oper_eq_linear_span]
    apply Submodule.span_le.mpr
    rintro d ⟨x, m, rfl⟩
    apply Submodule.subset_span
    refine ⟨UniversalEnvelopingAlgebra.ι R (x : L), (m : M), ?_⟩
    rw [universalEnvelopingAction_ι, UniversalEnvelopingAlgebra.augmentation_ι,
      zero_smul, sub_zero]
  · apply Submodule.span_le.mpr
    rintro d ⟨a, m, rfl⟩
    exact augmentationDifference_mem_actionSubmodule R L a m

/-- An operator in the actual augmentation kernel kills every coinvariant quotient vector. -/
theorem coinvariantAction_eq_zero (a : UniversalEnvelopingAlgebra R L)
    (ha : UniversalEnvelopingAlgebra.augmentation R L a = 0)
    (q : Coinvariants R L M) :
    universalEnvelopingAction R L (Coinvariants R L M) a q = 0 := by
  rw [coinvariantAction_eq_augmentation, ha, zero_smul]

/-- The native quotient comparison retains the actual represented coinvariant coefficients. -/
theorem envelopingCoinvariantEquiv_mk (m : M) :
    letI := universalEnvelopingModule R L M
    letI := universalEnvelopingModule R L (Coinvariants R L M)
    LieSubmodule.envelopingQuotientEquiv
        ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆ (Submodule.Quotient.mk m) =
      coinvariantProjection R L M m :=
  LieSubmodule.envelopingQuotientEquiv_mk _ m

variable {R L}
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- Coefficient change on coinvariants commutes with every actual enveloping operator. -/
theorem coinvariantMap_action (f : M →ₗ⁅R,L⁆ N) (a : UniversalEnvelopingAlgebra R L)
    (q : Coinvariants R L M) :
    coinvariantMap f (universalEnvelopingAction R L (Coinvariants R L M) a q) =
      universalEnvelopingAction R L (Coinvariants R L N) a (coinvariantMap f q) :=
  LieModuleHom.universalEnvelopingAction_map (coinvariantMap f) a q

/-- Descent to trivial coefficients retains the augmentation action for every operator. -/
theorem coinvariantLift_action [IsTrivial L N] (f : M →ₗ⁅R,L⁆ N)
    (a : UniversalEnvelopingAlgebra R L) (q : Coinvariants R L M) :
    coinvariantLift f (universalEnvelopingAction R L (Coinvariants R L M) a q) =
      (UniversalEnvelopingAlgebra.augmentation R L a) • coinvariantLift f q := by
  rw [coinvariantAction_eq_augmentation, map_smul]

end LieModule

namespace LieHom

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L' N] [LieModule R L' N]

/-- Joint Lie/coefficient change carries the source action submodule into the target one. -/
theorem actionSubmodule_le_comap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) :
    (⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆ : LieSubmodule R L M).toSubmodule ≤
      (⁅(⊤ : LieIdeal R L'), (⊤ : LieSubmodule R L' N)⁆ :
        LieSubmodule R L' N).toSubmodule.comap g := by
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span]
  apply Submodule.span_le.mpr
  rintro m ⟨x, n, rfl⟩
  change g ⁅(x : L), (n : M)⁆ ∈ ⁅(⊤ : LieIdeal R L'), (⊤ : LieSubmodule R L' N)⁆
  rw [hg]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (f x)) (LieSubmodule.mem_top (g n))

/-- Joint coefficient change descends to the actual coinvariants with native scalar restriction. -/
def restrictedCoinvariantMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) :
    letI := LieModule.universalEnvelopingModule R L (LieModule.Coinvariants R L M)
    letI := LieModule.universalEnvelopingModule R L' (LieModule.Coinvariants R L' N)
    letI : Module (UniversalEnvelopingAlgebra R L) (LieModule.Coinvariants R L' N) :=
      Module.compHom (LieModule.Coinvariants R L' N) (UniversalEnvelopingAlgebra.map R f).toRingHom
    LieModule.Coinvariants R L M →ₗ[UniversalEnvelopingAlgebra R L]
      LieModule.Coinvariants R L' N :=
  restrictedQuotientMap f g hg
    ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆
    ⁅(⊤ : LieIdeal R L'), (⊤ : LieSubmodule R L' N)⁆ (actionSubmodule_le_comap f g hg)

/-- The restricted coinvariant map retains the original represented coefficient change. -/
theorem restrictedCoinvariantMap_projection (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (hg : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (m : M) :
    letI := LieModule.universalEnvelopingModule R L (LieModule.Coinvariants R L M)
    letI := LieModule.universalEnvelopingModule R L' (LieModule.Coinvariants R L' N)
    letI : Module (UniversalEnvelopingAlgebra R L) (LieModule.Coinvariants R L' N) :=
      Module.compHom (LieModule.Coinvariants R L' N) (UniversalEnvelopingAlgebra.map R f).toRingHom
    restrictedCoinvariantMap f g hg (LieModule.coinvariantProjection R L M m) =
      LieModule.coinvariantProjection R L' N (g m) := rfl

end LieHom
