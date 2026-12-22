/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.BaseChange
import MathlibExt.LinearAlgebra.TensorProduct.SubalgebraLocalizationMembership

/-!
# A congruence subalgebra at two maximal ideals

In `ℤ × ℤ`, consider the subalgebra of pairs congruent modulo two. The pair `(1, 0)`
enters the tensor range at `(3)` but not at `(2)`.
-/

open scoped TensorProduct

noncomputable section

namespace SubalgebraLocalizationMembershipTests

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private abbrev A := ℤ × ℤ
private abbrev K := ZMod 2
private def left : A →ₐ[ℤ] K := ((Int.castRingHom K).comp (RingHom.fst ℤ ℤ)).toIntAlgHom
private def right : A →ₐ[ℤ] K := ((Int.castRingHom K).comp (RingHom.snd ℤ ℤ)).toIntAlgHom
private abbrev P := left.equalizer right
private abbrev marker : A := (1, 0)
private abbrev p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
private abbrev p3 : Ideal ℤ := Ideal.span {(3 : ℤ)}
local instance : p2.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
local instance : p3.IsMaximal := Int.ideal_span_isMaximal_of_prime 3
local instance : p2.IsPrime := (Int.ideal_span_isMaximal_of_prime 2).isPrime
local instance : p3.IsPrime := (Int.ideal_span_isMaximal_of_prime 3).isPrime
private abbrev S2 := Localization.AtPrime p2
private abbrev S3 := Localization.AtPrime p3

local instance : Module ℤ A := Algebra.toModule
local instance : Module ℤ (↥P) := Algebra.toModule
local instance : Module ℤ S2 := Algebra.toModule
local instance : Module ℤ S3 := Algebra.toModule
local instance : Module ℤ K := Algebra.toModule
local instance : Module ℤ (S2 ⊗[ℤ] K) := TensorProduct.instModule

example : marker ∉ P := by
  intro hm
  have h := (AlgHom.mem_equalizer left right marker).mp hm
  exact (by decide : (1 : K) ≠ 0) h

private def twiceMarker : P := ⟨(2, 0), (AlgHom.mem_equalizer left right _).mpr (by
  change ((2 : ℤ) : K) = 0
  decide)⟩

private def denom : p3.primeCompl := ⟨2, fun hm ↦
  (by decide : ¬ (3 : ℤ) ∣ 2) (Ideal.mem_span_singleton.mp hm)⟩

private def half : S3 := IsLocalization.mk' S3 1 denom
private abbrev extension3 := Algebra.TensorProduct.map (AlgHom.id S3 S3) P.val
private abbrev extension2 := Algebra.TensorProduct.map (AlgHom.id S2 S2) P.val

/-- A specified fraction tensor in the native domain maps to the unit tensor at `(3)`. -/
private theorem marker_at_three :
    extension3 (half ⊗ₜ[ℤ] twiceMarker) = (1 : S3) ⊗ₜ[ℤ] marker := by
  change half ⊗ₜ[ℤ] ((2 : ℤ) • marker) = _
  have h : algebraMap ℤ S3 2 * half = 1 :=
    (IsLocalization.mk'_spec' S3 1 denom).trans (map_one _)
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, h]

example : (1 : S3) ⊗ₜ[ℤ] marker ∈ P.baseChange S3 :=
  ⟨half ⊗ₜ[ℤ] twiceMarker, marker_at_three⟩

private def difference : A →ₗ[ℤ] K := left.toLinearMap - right.toLinearMap

private theorem difference_marker : difference marker = 1 := by
  change (1 : K) - 0 = 1
  exact sub_zero _

private theorem difference_extension2 (z : S2 ⊗[ℤ] P) :
    difference.lTensor S2 (extension2 z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    have h : difference a.val = 0 := sub_eq_zero.mpr a.property
    change s ⊗ₜ[ℤ] difference a.val = 0
    rw [h, TensorProduct.tmul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- The mod-two difference of the localized marker is nonzero at `(2)`. -/
example : (1 : S2) ⊗ₜ[ℤ] marker ∉ P.baseChange S2 := by
  rintro ⟨z, hz⟩
  have he := congrArg (difference.lTensor S2) hz
  change difference.lTensor S2 (extension2 z) = (1 : S2) ⊗ₜ[ℤ] difference marker at he
  rw [difference_extension2, difference_marker] at he
  let f := TensorProduct.mk ℤ S2 K 1
  have h : f 1 = f 0 := he.symm.trans (map_zero f).symm
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists p2.primeCompl f).mp h
  have hc : (s.val : K) = 0 := by
    change s.val • (1 : K) = s.val • (0 : K) at hs
    simpa only [zsmul_eq_mul, mul_one, mul_zero] using hs
  exact s.property (Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc))

example : (1 : S2) ⊗ₜ[ℤ] twiceMarker.val ∈ P.baseChange S2 :=
  (Subalgebra.mem_iff_forall_tmul_mem_baseChange_atPrime P twiceMarker.val).mp
    twiceMarker.property p2

end SubalgebraLocalizationMembershipTests
