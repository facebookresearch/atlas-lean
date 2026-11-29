/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The universal property of Lie-module quotients

A coefficient map vanishing on a Lie submodule descends uniquely through the native quotient.
The descended map is equivariant because every quotient vector has a representative and the
quotient projection commutes with the Lie action. Maps of quotients compose and their kernels
and ranges are the images of the corresponding native submodules. The coefficient carriers
may lie in different universes.
-/

@[expose] public section
noncomputable section

universe u v w w' w''

namespace LieSubmodule

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N]

/-- Quotient coefficient maps are determined by their values on actual representatives. -/
theorem quotientHom_ext (S : LieSubmodule R L M) {f g : M ⧸ S →ₗ⁅R,L⁆ N}
    (h : f.comp (Quotient.mk' S) = g.comp (Quotient.mk' S)) : f = g := by
  apply LieModuleHom.ext
  intro q
  obtain ⟨m, rfl⟩ := Quotient.surjective_mk' S q
  exact LieModuleHom.congr_fun h m

/-- An equivariant map killing S descends along the native Lie quotient by S. -/
def liftQ (S : LieSubmodule R L M) (f : M →ₗ⁅R,L⁆ N) (h : S ≤ f.ker) :
    M ⧸ S →ₗ⁅R,L⁆ N :=
  { S.toSubmodule.liftQ f.toLinearMap h with
    map_lie' := by
      intro x q
      obtain ⟨m, rfl⟩ := Quotient.surjective_mk' S q
      change f ⁅x, m⁆ = ⁅x, f m⁆
      exact f.map_lie x m }

/-- The descended map sends the class of m to the original value f(m). -/
theorem liftQ_mk (S : LieSubmodule R L M) (f : M →ₗ⁅R,L⁆ N) (h : S ≤ f.ker) (m : M) :
    liftQ S f h (Quotient.mk' S m) = f m := rfl

/-- Composing descent with the actual quotient projection recovers the original map. -/
theorem liftQ_comp_mk (S : LieSubmodule R L M) (f : M →ₗ⁅R,L⁆ N) (h : S ≤ f.ker) :
    (liftQ S f h).comp (Quotient.mk' S) = f := by
  apply LieModuleHom.ext
  intro m
  rfl

/-- Every factorization through the native quotient is the descended map. -/
theorem liftQ_unique (S : LieSubmodule R L M) (f : M →ₗ⁅R,L⁆ N) (h : S ≤ f.ker)
    (g : M ⧸ S →ₗ⁅R,L⁆ N) (hg : g.comp (Quotient.mk' S) = f) : g = liftQ S f h := by
  apply quotientHom_ext S
  exact hg.trans (liftQ_comp_mk S f h).symm

/-- Equivariant maps from the quotient correspond to actual coefficient maps killing S. -/
def quotientHomEquiv (S : LieSubmodule R L M) :
    (M ⧸ S →ₗ⁅R,L⁆ N) ≃ {f : M →ₗ⁅R,L⁆ N // S ≤ f.ker} where
  toFun g := ⟨g.comp (Quotient.mk' S), by
    intro m hm
    change g (Quotient.mk' S m) = 0
    rw [(Quotient.mk_eq_zero S).mpr hm, map_zero]⟩
  invFun f := liftQ S f.val f.property
  left_inv g := by
    apply quotientHom_ext S
    apply LieModuleHom.ext
    intro m
    rfl
  right_inv f := by
    apply Subtype.ext
    exact liftQ_comp_mk S f.val f.property

/-- The descended kernel is the image of the original kernel in the actual quotient. -/
theorem liftQ_ker (S : LieSubmodule R L M) (f : M →ₗ⁅R,L⁆ N) (h : S ≤ f.ker) :
    (liftQ S f h).ker = f.ker.map (Quotient.mk' S) := by
  apply LieSubmodule.toSubmodule_injective
  change (S.toSubmodule.liftQ f.toLinearMap h).ker =
    f.toLinearMap.ker.map S.toSubmodule.mkQ
  exact Submodule.ker_liftQ S.toSubmodule f.toLinearMap h

/-- Descending a coefficient map preserves its range, including nonzero images. -/
theorem liftQ_range (S : LieSubmodule R L M) (f : M →ₗ⁅R,L⁆ N) (h : S ≤ f.ker) :
    (liftQ S f h).range = f.range := by
  apply LieSubmodule.toSubmodule_injective
  change (S.toSubmodule.liftQ f.toLinearMap h).range = f.toLinearMap.range
  exact Submodule.range_liftQ S.toSubmodule f.toLinearMap h

variable [LieModule R L N]

/-- An equivariant coefficient map preserving submodules induces a map of their quotients. -/
def mapQ (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (f : M →ₗ⁅R,L⁆ N) (h : S ≤ T.comap f) : M ⧸ S →ₗ⁅R,L⁆ N ⧸ T :=
  liftQ S ((Quotient.mk' T).comp f) (by
    intro m hm
    change Quotient.mk' T (f m) = 0
    exact (Quotient.mk_eq_zero T).mpr (h hm))

/-- Quotient coefficient change carries the actual class of m to the class of f(m). -/
theorem mapQ_mk (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (f : M →ₗ⁅R,L⁆ N) (h : S ≤ T.comap f) (m : M) :
    mapQ S T f h (Quotient.mk' S m) = Quotient.mk' T (f m) := rfl

/-- The quotient map and the original coefficient map commute with the quotient projections. -/
theorem mapQ_comp_mk (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (f : M →ₗ⁅R,L⁆ N) (h : S ≤ T.comap f) :
    (mapQ S T f h).comp (Quotient.mk' S) = (Quotient.mk' T).comp f := by
  apply LieModuleHom.ext
  intro m
  rfl

/-- The identity coefficient map induces the identity of the actual quotient. -/
theorem mapQ_id (S : LieSubmodule R L M) (h : S ≤ S.comap LieModuleHom.id) :
    mapQ S S LieModuleHom.id h = LieModuleHom.id := by
  apply quotientHom_ext S
  apply LieModuleHom.ext
  intro m
  rfl

/-- The kernel of quotient coefficient change is the image of the pullback target submodule. -/
theorem mapQ_ker (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (f : M →ₗ⁅R,L⁆ N) (h : S ≤ T.comap f) :
    (mapQ S T f h).ker = (T.comap f).map (Quotient.mk' S) := by
  apply LieSubmodule.toSubmodule_injective
  change (Submodule.mapQ S.toSubmodule T.toSubmodule f.toLinearMap h).ker =
    (T.toSubmodule.comap f.toLinearMap).map S.toSubmodule.mkQ
  exact Submodule.ker_mapQ S.toSubmodule T.toSubmodule f.toLinearMap h

/-- The quotient coefficient range is the image of the original range under projection. -/
theorem mapQ_range (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (f : M →ₗ⁅R,L⁆ N) (h : S ≤ T.comap f) :
    (mapQ S T f h).range = f.range.map (Quotient.mk' T) := by
  apply LieSubmodule.toSubmodule_injective
  change (Submodule.mapQ S.toSubmodule T.toSubmodule f.toLinearMap h).range =
    f.toLinearMap.range.map T.toSubmodule.mkQ
  exact Submodule.range_mapQ S.toSubmodule T.toSubmodule f.toLinearMap h

section Composition

variable {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

/-- Quotient coefficient change respects composition through different coefficient universes. -/
theorem mapQ_comp (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (V : LieSubmodule R L P) (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ P)
    (hf : S ≤ T.comap f) (hg : T ≤ V.comap g) (hgf : S ≤ V.comap (g.comp f)) :
    mapQ S V (g.comp f) hgf = (mapQ T V g hg).comp (mapQ S T f hf) := by
  apply quotientHom_ext S
  apply LieModuleHom.ext
  intro m
  rfl

/-- Postcomposing a descended coefficient map agrees with descending the composite. -/
theorem comp_liftQ (S : LieSubmodule R L M) (f : M →ₗ⁅R,L⁆ N)
    (g : N →ₗ⁅R,L⁆ P) (hf : S ≤ f.ker) (hgf : S ≤ (g.comp f).ker) :
    g.comp (liftQ S f hf) = liftQ S (g.comp f) hgf := by
  apply quotientHom_ext S
  apply LieModuleHom.ext
  intro m
  rfl

/-- Descent after quotient coefficient change agrees with descending the original composite. -/
theorem liftQ_comp_mapQ (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ P) (hf : S ≤ T.comap f)
    (hg : T ≤ g.ker) (hgf : S ≤ (g.comp f).ker) :
    (liftQ T g hg).comp (mapQ S T f hf) = liftQ S (g.comp f) hgf := by
  apply quotientHom_ext S
  apply LieModuleHom.ext
  intro m
  rfl

end Composition

end LieSubmodule
