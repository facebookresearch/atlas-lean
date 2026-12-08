/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua; assistance: Codex
module

import MathlibExt.RingTheory.LocalRing.MinimalFreeResolution
import MathlibExt.RingTheory.LocalRing.CotangentGenerators
import MathlibExt.RingTheory.Regular.FiniteProjectiveDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Finite covers and regular-ring bounds on concrete modules

A minimal finite free cover of the rational three-dimensional module is
bijective. Its preimage of `(1, 2, 3)` is nonzero. The zero-bound finite
resolution has a nonzero terminal term, and the rational cotangent list is
regular with length zero.

The integral mod-two module is not projective. Regularity of the integer
ring gives a finite positive projective-dimension bound for this module.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace FiniteLocalRegularIntegerTests

private abbrev V := Fin 3 → ℚ
private def point : V := fun i => (i.val : ℚ) + 1

private theorem point_ne_zero : point ≠ 0 := by
  intro h
  have h₀ := congrFun h (0 : Fin 3)
  norm_num [point] at h₀

example : ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℚ P)
    (_ : Module.Free ℚ P) (_ : Module.Finite ℚ P)
    (p : P →ₗ[ℚ] V) (x : P),
    Function.Bijective p ∧ p x = point ∧ x ≠ 0 := by
  obtain ⟨P, hAdd, hModule, hFree, hFinite, p, hp, hker⟩ :=
    Module.exists_minimal_finite_presentation ℚ V
  letI : AddCommGroup P := hAdd
  letI : Module ℚ P := hModule
  letI : Module.Free ℚ P := hFree
  letI : Module.Finite ℚ P := hFinite
  have hker₀ : LinearMap.ker p = ⊥ := by
    apply le_antisymm
    · simpa [IsLocalRing.maximalIdeal_eq_bot] using hker
    · exact bot_le
  have hi : Function.Injective p := (LinearMap.ker_eq_bot).mp hker₀
  obtain ⟨x, hx⟩ := hp point
  refine ⟨P, hAdd, hModule, hFree, hFinite, p, x, ⟨hi, hp⟩, hx, ?_⟩
  intro hzero
  apply point_ne_zero
  calc
    point = p x := hx.symm
    _ = 0 := by rw [hzero, map_zero]

private abbrev MV : ModuleCat ℚ := ModuleCat.of ℚ V

private theorem pdV₀ : HasProjectiveDimensionLE MV 0 := by
  infer_instance

private def resolution := Module.finiteResolutionOfHasProjectiveDimensionLE ℚ V 0 pdV₀

example : resolution.bound = 0 ∧ resolution.IsMinimal ∧
    ¬ IsZero (resolution.mappedComplex.X 0) := by
  exact ⟨Module.finiteResolutionOfHasProjectiveDimensionLE_bound ℚ V 0 pdV₀,
    Module.finiteResolutionOfHasProjectiveDimensionLE_isMinimal ℚ V 0 pdV₀,
    Module.finiteResolutionOfHasProjectiveDimensionLE_terminal_nonzero ℚ V 0 pdV₀
      (ModuleCat.projectiveDimension_eq_zero_of_projective MV)⟩

example : RingTheory.Sequence.IsRegular ℚ (IsLocalRing.cotangentFamilyList ℚ) ∧
    ((IsLocalRing.cotangentFamilyList ℚ).length : WithBot ℕ∞) = 0 := by
  have hlen := IsRegularLocalRing.cotangentFamilyList_length_eq_ringKrullDim ℚ
  exact ⟨IsRegularLocalRing.isRegular_of_span_eq_maximalIdeal (R := ℚ)
    (IsLocalRing.cotangentFamilyList ℚ) (IsLocalRing.cotangentFamilyList_span ℚ) hlen,
    hlen.trans (ringKrullDim_eq_zero_of_field ℚ)⟩

private abbrev Q : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)

private theorem finiteQ : Module.Finite ℤ Q := by
  let f : ℤ →ₗ[ℤ] Q := (Int.castAddHom (ZMod 2)).toIntLinearMap
  exact Module.Finite.of_surjective f ZMod.intCast_surjective

private theorem quotient_not_projective : ¬ Module.Projective ℤ Q := by
  intro hprojective
  letI : Module.Projective ℤ Q := hprojective
  letI : Module.Flat ℤ Q := inferInstance
  have hr : IsRegular (2 : ℤ) := IsRegular.of_ne_zero (by decide)
  have hz : (2 : ℤ) • (1 : Q) = (2 : ℤ) • (0 : Q) := by
    change ((2 : ℤ) : ZMod 2) * 1 = ((2 : ℤ) : ZMod 2) * 0
    decide
  have h := (Module.Flat.isSMulRegular_of_isRegular (M := Q) hr) hz
  exact (by decide : (1 : ZMod 2) ≠ 0) h

example : ¬ Module.Projective ℤ Q ∧
    ∃ n : ℕ, 0 < n ∧ HasProjectiveDimensionLE Q n := by
  letI : Module.Finite ℤ Q := finiteQ
  obtain ⟨n, hn⟩ := ModuleCat.exists_hasProjectiveDimensionLE_of_isRegularRing ℤ Q
  refine ⟨quotient_not_projective, n, ?_, hn⟩
  by_contra h
  have hn₀ : n = 0 := by omega
  subst n
  have hprojective : Projective Q :=
    (projective_iff_hasProjectiveDimensionLE_zero Q).mpr hn
  exact quotient_not_projective
    ((IsProjective.iff_projective (R := ℤ) (ZMod 2)).mpr hprojective)

end FiniteLocalRegularIntegerTests
