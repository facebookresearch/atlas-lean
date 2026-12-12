/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupPermutationFiniteOrbitsKourovka12Problem10
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Support

/-!
# Tests for the free group of rank 2 in `Sym(ℕ)` with finitely many orbits

Uses `freeGroupEmbedsFiniteOrbits_holds` on concrete elements of `FreeGroup (Fin 2)`: the
images of the two generators do not commute (injectivity), the commutator of the generators has
finitely many orbits, the identity has infinitely many orbits (so `w ≠ 1` is needed), and the
image of every non-identity element has only finitely many fixed points.
-/

namespace MathlibExtTest.GroupTheory.FreeGroupPermutationFiniteOrbitsKourovka12Problem10

open MathlibExt.GroupTheory.FreeGroupPermutationFiniteOrbitsKourovka12Problem10Wanted

-- Injectivity on a non-degenerate pair: the images of the two generators do not commute.
example : ∃ f : FreeGroup (Fin 2) →* Equiv.Perm ℕ,
    f (FreeGroup.of 0) * f (FreeGroup.of 1) ≠ f (FreeGroup.of 1) * f (FreeGroup.of 0) := by
  obtain ⟨f, hf, -⟩ := freeGroupEmbedsFiniteOrbits_holds
  refine ⟨f, fun h => ?_⟩
  rw [← map_mul, ← map_mul] at h
  exact absurd (hf h) (by decide)

-- The finite-orbit clause on a non-identity element that is not a power of a generator: the
-- commutator of the two generators acts with finitely many orbits.
example : ∃ f : FreeGroup (Fin 2) →* Equiv.Perm ℕ, Function.Injective f ∧
    Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers
      (f (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹))) ℕ) := by
  obtain ⟨f, hf, hfin⟩ := freeGroupEmbedsFiniteOrbits_holds
  exact ⟨f, hf, hfin _ (by decide)⟩

-- The hypothesis `w ≠ 1` cannot be dropped: the identity element has infinitely many orbits.
example : ∃ f : FreeGroup (Fin 2) →* Equiv.Perm ℕ, Function.Injective f ∧
    ¬ Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers (f 1)) ℕ) := by
  obtain ⟨f, hf, -⟩ := freeGroupEmbedsFiniteOrbits_holds
  refine ⟨f, hf, fun hfin => ?_⟩
  have hinj : Function.Injective (fun a : ℕ => (Quotient.mk'' a :
      MulAction.orbitRel.Quotient (Subgroup.zpowers (f 1)) ℕ)) := by
    intro a b hab
    obtain ⟨⟨γ, hγ⟩, hγb⟩ :=
      MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact' hab))
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hγ
    change (f 1 ^ k) b = a at hγb
    rw [map_one, one_zpow, Equiv.Perm.one_apply] at hγb
    exact hγb.symm
  have := Finite.of_injective _ hinj
  exact not_finite ℕ

-- Corollary: the image of every non-identity element fixes only finitely many points.
example : ∃ f : FreeGroup (Fin 2) →* Equiv.Perm ℕ, Function.Injective f ∧
    ∀ w : FreeGroup (Fin 2), w ≠ 1 → Finite {x : ℕ // f w x = x} := by
  obtain ⟨f, hf, hfin⟩ := freeGroupEmbedsFiniteOrbits_holds
  refine ⟨f, hf, fun w hw => ?_⟩
  have := hfin w hw
  refine Finite.of_injective (fun x : {x : ℕ // f w x = x} => (Quotient.mk'' x.1 :
      MulAction.orbitRel.Quotient (Subgroup.zpowers (f w)) ℕ)) fun x y hxy => ?_
  obtain ⟨⟨γ, hγ⟩, hγy⟩ :=
    MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact' hxy))
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hγ
  change (f w ^ k) y.1 = x.1 at hγy
  rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self y.2 k] at hγy
  exact Subtype.ext hγy.symm

end MathlibExtTest.GroupTheory.FreeGroupPermutationFiniteOrbitsKourovka12Problem10
