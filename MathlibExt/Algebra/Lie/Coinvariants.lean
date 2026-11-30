/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.QuotientUniversal
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.IdealOperations

/-!
# Coinvariants of Lie modules

Coinvariants are the native quotient by the action submodule ⁅top, top⁆. Every Lie action becomes
zero in this quotient. Equivariant maps from M to a trivial Lie module factor uniquely through
the projection, and coefficient maps induce maps on coinvariants. This construction uses the
existing Lie ideal action on submodules and the existing quotient carrier.
-/

@[expose] public section
noncomputable section

universe u v w w' w''

namespace LieModule

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]
  (M : Type w) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Coinvariants are the native quotient of M by its actual Lie action submodule. -/
abbrev Coinvariants := M ⧸ ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆

/-- The native quotient projection sends each coefficient to its coinvariant class. -/
def coinvariantProjection : M →ₗ⁅R,L⁆ Coinvariants R L M :=
  LieSubmodule.Quotient.mk' ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆

/-- Every Lie generator acts trivially on the genuine coinvariant quotient. -/
instance coinvariantsIsTrivial : IsTrivial L (Coinvariants R L M) where
  trivial x q := by
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk'
      ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆ q
    change coinvariantProjection R L M ⁅x, m⁆ = 0
    apply (LieSubmodule.Quotient.mk_eq_zero
      ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆).mpr
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top m)

/-- The projection is surjective onto the actual quotient classes. -/
theorem coinvariantProjection_surjective : Function.Surjective (coinvariantProjection R L M) :=
  LieSubmodule.Quotient.surjective_mk' _

/-- Exactly the vectors in the native action submodule have zero coinvariant class. -/
theorem coinvariantProjection_eq_zero (m : M) :
    coinvariantProjection R L M m = 0 ↔
      m ∈ ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆ :=
  LieSubmodule.Quotient.mk_eq_zero _

variable {R L M}
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- An equivariant map to a trivial coefficient module kills the whole native action submodule. -/
theorem actionSubmodule_le_ker [IsTrivial L N] (f : M →ₗ⁅R,L⁆ N) :
    ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆ ≤ f.ker := by
  apply (LieSubmodule.lie_le_iff (N := (⊤ : LieSubmodule R L M))
    (N' := f.ker) (I := (⊤ : LieIdeal R L))).mpr
  intro x hx m hm
  change f ⁅x, m⁆ = 0
  rw [f.map_lie]
  exact trivial_lie_zero L N x (f m)

/-- Equivariant maps to trivial coefficients descend through the coinvariant quotient. -/
def coinvariantLift [IsTrivial L N] (f : M →ₗ⁅R,L⁆ N) : Coinvariants R L M →ₗ⁅R,L⁆ N :=
  LieSubmodule.liftQ _ f (actionSubmodule_le_ker f)

/-- Coinvariant descent retains every actual coefficient value. -/
theorem coinvariantLift_projection [IsTrivial L N] (f : M →ₗ⁅R,L⁆ N) (m : M) :
    coinvariantLift f (coinvariantProjection R L M m) = f m := rfl

/-- The coinvariant projection is universal for equivariant maps to trivial coefficients. -/
def coinvariantHomEquiv [IsTrivial L N] :
    (Coinvariants R L M →ₗ⁅R,L⁆ N) ≃ (M →ₗ⁅R,L⁆ N) where
  toFun f := f.comp (coinvariantProjection R L M)
  invFun f := coinvariantLift f
  left_inv f := by
    apply LieSubmodule.quotientHom_ext
      ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆
    apply LieModuleHom.ext
    intro m
    rfl
  right_inv f := by
    apply LieModuleHom.ext
    intro m
    rfl

/-- A coefficient map induces the actual map of coinvariant quotient classes. -/
def coinvariantMap (f : M →ₗ⁅R,L⁆ N) :
    Coinvariants R L M →ₗ⁅R,L⁆ Coinvariants R L N :=
  coinvariantLift ((coinvariantProjection R L N).comp f)

/-- Coinvariant coefficient change maps the class of m to the class of f(m). -/
theorem coinvariantMap_projection (f : M →ₗ⁅R,L⁆ N) (m : M) :
    coinvariantMap f (coinvariantProjection R L M m) = coinvariantProjection R L N (f m) := rfl

/-- A surjective coefficient map induces a surjective map on coinvariants. -/
theorem coinvariantMap_surjective (f : M →ₗ⁅R,L⁆ N) (hf : Function.Surjective f) :
    Function.Surjective (coinvariantMap f) := by
  intro q
  obtain ⟨n, rfl⟩ := coinvariantProjection_surjective R L N q
  obtain ⟨m, rfl⟩ := hf n
  exact ⟨coinvariantProjection R L M m, rfl⟩

/-- The identity coefficient map induces the identity on coinvariants. -/
theorem coinvariantMap_id : coinvariantMap (LieModuleHom.id : M →ₗ⁅R,L⁆ M) = LieModuleHom.id := by
  apply LieSubmodule.quotientHom_ext ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆
  apply LieModuleHom.ext
  intro m
  rfl

section Composition

variable {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

/-- Coinvariant coefficient change respects composition in independent coefficient universes. -/
theorem coinvariantMap_comp (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ P) :
    coinvariantMap (g.comp f) = (coinvariantMap g).comp (coinvariantMap f) := by
  apply LieSubmodule.quotientHom_ext ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆
  apply LieModuleHom.ext
  intro m
  rfl

/-- Maps to trivial coefficients factor naturally through coefficient change on coinvariants. -/
theorem coinvariantLift_comp [IsTrivial L P] (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ P) :
    coinvariantLift (g.comp f) = (coinvariantLift g).comp (coinvariantMap f) := by
  apply LieSubmodule.quotientHom_ext ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆
  apply LieModuleHom.ext
  intro m
  rfl

end Composition

/-- A trivial Lie module is equivalent to its actual coinvariants by the native projection. -/
def coinvariantsOfTrivialEquiv [IsTrivial L M] : Coinvariants R L M ≃ₗ⁅R,L⁆ M where
  toLieModuleHom := coinvariantLift LieModuleHom.id
  invFun := coinvariantProjection R L M
  left_inv q := by
    obtain ⟨m, rfl⟩ := coinvariantProjection_surjective R L M q
    rfl
  right_inv m := rfl

end LieModule
