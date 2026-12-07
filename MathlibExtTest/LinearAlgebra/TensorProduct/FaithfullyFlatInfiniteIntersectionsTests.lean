/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FaithfullyFlatInfiniteIntersections
import Mathlib.Tactic.NormNum

/-!
# Integer and rational components of the coefficient algebra

The integer component detects a nonzero class of `ℤ/2ℤ` after tensoring. The rational
component supplies a tensor with unequal projected values in `ℤ × ℚ` even though
the two projected integer entries are both zero.
-/

open scoped TensorProduct

noncomputable section

namespace FaithfullyFlatInfiniteIntersectionsTests

private abbrev B := ℤ × ℚ
private abbrev A := ℤ × ℤ
private abbrev tower := Subalgebra.powTwoCongruence
private abbrev common : Subalgebra ℤ A := ⨅ n, tower n
private abbrev first : A →ₐ[ℤ] ℤ := AlgHom.fst ℤ ℤ ℤ
private abbrev second : A →ₐ[ℤ] ℤ := AlgHom.snd ℤ ℤ ℤ

example : Module.FaithfullyFlat ℤ B := Subalgebra.intRat_faithfullyFlat

/-- Faithful flatness detects the nonzero class modulo two. -/
example : (1 : B) ⊗ₜ[ℤ] (1 : ZMod 2) ≠ 0 := by
  let _ : Module.FaithfullyFlat ℤ B := Subalgebra.intRat_faithfullyFlat
  intro h
  exact one_ne_zero
    ((Module.FaithfullyFlat.one_tmul_eq_zero_iff ℤ (ZMod 2) (A := B) 1).mp h)

private def torsionRead : B ⊗[ℤ] ZMod 2 →ₗ[ℤ] ZMod 2 :=
  (TensorProduct.lid ℤ (ZMod 2)).toLinearMap.comp
    ((LinearMap.fst ℤ ℤ ℚ).rTensor (ZMod 2))

/-- The actual integer coefficient projection detects the torsion class, and the
rational summand alone does not contribute to this projection. -/
example : torsionRead ((1 : B) ⊗ₜ[ℤ] (1 : ZMod 2)) = 1 ∧
    torsionRead (((0, 1) : B) ⊗ₜ[ℤ] (1 : ZMod 2)) = 0 := by
  constructor
  · change (1 : ℤ) • (1 : ZMod 2) = 1
    exact one_smul _ _
  · change (0 : ℤ) • (1 : ZMod 2) = 0
    exact zero_smul _ _

private abbrev inclusion (S : Subalgebra ℤ A) :=
  Algebra.TensorProduct.map (AlgHom.id B B) S.val

private def read (p : A →ₐ[ℤ] ℤ) : B ⊗[ℤ] A →ₐ[B] B :=
  (Algebra.TensorProduct.rid ℤ B B).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id B B) p)

private theorem eight_mem : ((8, 0) : A) ∈ tower 3 := by
  change ((8 : ℤ) : ZMod 8) = ((0 : ℤ) : ZMod 8)
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub 8 0 8).mpr ⟨-1, by norm_num⟩

private def source : B ⊗[ℤ] tower 3 := ((0, 1 / 8) : B) ⊗ₜ[ℤ] ⟨(8, 0), eight_mem⟩
private def marker : B ⊗[ℤ] A := ((0, 1) : B) ⊗ₜ[ℤ] ((1, 0) : A)

/-- Evaluate the actual included tensor on both coordinates; the rational entries
are different, while both integer entries are zero. -/
example : read first (inclusion (tower 3) source) = (0, 1) ∧
    read second (inclusion (tower 3) source) = (0, 0) := by
  constructor
  · change (8 : ℤ) • ((0, 1 / 8) : B) = (0, 1)
    apply Prod.ext
    · change (8 : ℤ) • (0 : ℤ) = 0
      exact smul_zero _
    · change (8 : ℤ) • (1 / 8 : ℚ) = 1
      norm_num [Algebra.smul_def]
  · change (0 : ℤ) • ((0, 1 / 8) : B) = 0
    exact zero_smul _ _

/-- The marker has the same two readings, computed directly on its own pure tensor. -/
example : read first marker = (0, 1) ∧ read second marker = (0, 0) ∧ marker ≠ 0 := by
  have hfirst : read first marker = (0, 1) := by
    change (1 : ℤ) • ((0, 1) : B) = (0, 1)
    exact one_smul _ _
  have hsecond : read second marker = (0, 0) := by
    change (0 : ℤ) • ((0, 1) : B) = 0
    exact zero_smul _ _
  refine ⟨hfirst, hsecond, fun hz ↦ ?_⟩
  have h := hfirst.symm.trans ((congrArg (read first) hz).trans (map_zero (read first)))
  exact one_ne_zero (congrArg Prod.snd h)

/-- The concrete preimage maps to the marker by balancing the integer scalar `8`. -/
example : inclusion (tower 3) source = marker := by
  change ((0, 1 / 8) : B) ⊗ₜ[ℤ] ((8, 0) : A) = marker
  have hs : ((8, 0) : A) = (8 : ℤ) • ((1, 0) : A) := rfl
  rw [hs, TensorProduct.tmul_smul]
  have hb : (8 : ℤ) • ((0, 1 / 8) : B) = (0, 1) := by
    apply Prod.ext
    · change (8 : ℤ) • (0 : ℤ) = 0
      exact smul_zero _
    · change (8 : ℤ) • (1 / 8 : ℚ) = 1
      norm_num [Algebra.smul_def]
  exact congrArg (fun b : B ↦ b ⊗ₜ[ℤ] ((1, 0) : A)) hb

/-- Both native point maps agree on the actual common image. -/
private theorem common_reads (z : B ⊗[ℤ] common) :
    read first (inclusion common z) = read second (inclusion common z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b a =>
    have h : a.val ∈ first.equalizer second := by
      rw [← Subalgebra.iInf_powTwoCongruence]
      exact a.property
    exact congrArg (fun x : ℤ ↦ x • b) h
  | add x y hx hy => simp only [map_add, hx, hy]

example : marker ∉ (inclusion common).range := by
  rintro ⟨z, hz⟩
  have h := common_reads z
  change inclusion common z = marker at hz
  rw [hz] at h
  change (1 : ℤ) • ((0, 1) : B) = (0 : ℤ) • ((0, 1) : B) at h
  rw [one_smul, zero_smul] at h
  exact one_ne_zero (congrArg Prod.snd h)

example : marker ∈ ⨅ n, (inclusion (tower n)).range :=
  Subalgebra.faithfullyFlat_tensor_intersection_counterexample.1

example : marker ∉ (inclusion common).range :=
  Subalgebra.faithfullyFlat_tensor_intersection_counterexample.2

end FaithfullyFlatInfiniteIntersectionsTests
