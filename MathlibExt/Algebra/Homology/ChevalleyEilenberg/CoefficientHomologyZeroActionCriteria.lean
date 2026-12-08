/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroNaturality

/-!
# Vanishing and torsion criteria for actual CE degree-zero coefficient homology

The action-span quotient description detects vanishing of actual native
degree-zero CE homology. A surjective action of one Lie element forces
vanishing. If one Lie element acts by a specified scalar, that scalar
annihilates every actual degree-zero coefficient class. These criteria
retain the actual coefficient action and use no flatness or projectivity.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ChevalleyEilenberg.CoefficientHomologyZero

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
local notation "C" => coefficientComplex R L M

/-- Native degree-zero coefficient homology vanishes exactly when actual Lie actions span the module. -/
theorem subsingleton_iff_actionSpan_eq_top :
    Subsingleton (C.homology 0) ↔ actionSpan R L M = ⊤ := by
  constructor
  · intro h
    letI := h
    apply top_unique
    intro m _
    exact (classOf_eq_zero_iff R L M m).mp (Subsingleton.elim _ _)
  · intro h
    refine ⟨?_⟩
    intro a b
    obtain ⟨m, rfl⟩ := classMap_surjective R L M a
    obtain ⟨n, rfl⟩ := classMap_surjective R L M b
    have hm : classOf R L M m = 0 := (classOf_eq_zero_iff R L M m).mpr (by rw [h]; trivial)
    have hn : classOf R L M n = 0 := (classOf_eq_zero_iff R L M n).mpr (by rw [h]; trivial)
    rw [hm, hn]

/-- A surjective actual action of a single Lie element forces degree-zero coefficient homology to vanish. -/
theorem subsingleton_of_surjective_action (x : L)
    (hx : Function.Surjective (fun m : M => ⁅x, m⁆)) : Subsingleton (C.homology 0) := by
  apply (subsingleton_iff_actionSpan_eq_top R L M).mpr
  apply top_unique
  intro m _
  obtain ⟨n, rfl⟩ := hx m
  exact lie_mem_actionSpan R L M x n

/-- A specified scalar actual Lie action annihilates every native coefficient homology class. -/
theorem scalar_smul_classOf_eq_zero (x : L) (r : R)
    (hx : ∀ m : M, ⁅x, m⁆ = r • m) (m : M) : r • classOf R L M m = 0 := by
  have h := classOf_lie R L M x m
  rw [hx, map_smul] at h
  exact h

/-- A specified scalar actual Lie action annihilates the entire actual native H₀ module. -/
theorem scalar_smul_homology_eq_zero (x : L) (r : R)
    (hx : ∀ m : M, ⁅x, m⁆ = r • m) (z : C.homology 0) : r • z = 0 := by
  obtain ⟨m, rfl⟩ := classMap_surjective R L M z
  exact scalar_smul_classOf_eq_zero R L M x r hx m

/-- An invertible scalar actual Lie action forces the native degree-zero coefficient module to vanish. -/
theorem subsingleton_of_unit_scalar_action (x : L) (r : Rˣ)
    (hx : ∀ m : M, ⁅x, m⁆ = (r : R) • m) : Subsingleton (C.homology 0) := by
  apply subsingleton_of_surjective_action R L M x
  intro m
  refine ⟨(↑r⁻¹ : R) • m, ?_⟩
  rw [hx, smul_smul]
  simp only [← Units.val_mul, Units.mul_inv, Units.val_one, one_smul]

end ChevalleyEilenberg.CoefficientHomologyZero
