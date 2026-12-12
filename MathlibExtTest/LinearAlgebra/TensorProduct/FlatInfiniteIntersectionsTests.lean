/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FlatInfiniteIntersections
import Mathlib.Tactic.NormNum

/-!
# Rational tensor witnesses for congruent integer pairs

The pair `(8,0)` satisfies the third congruence but not the fourth. Tensoring it
with `1/8` gives actual projected values `1` and `0` in the third tensor image,
which are impossible in the tensor image of the infinite intersection.
-/

open scoped TensorProduct

noncomputable section

namespace FlatInfiniteIntersectionsTests

private abbrev first : ℤ × ℤ →ₐ[ℤ] ℤ := AlgHom.fst ℤ ℤ ℤ
private abbrev second : ℤ × ℤ →ₐ[ℤ] ℤ := AlgHom.snd ℤ ℤ ℤ
private abbrev tower := Subalgebra.powTwoCongruence
private abbrev common : Subalgebra ℤ (ℤ × ℤ) := ⨅ n, tower n

private abbrev inclusion (S : Subalgebra ℤ (ℤ × ℤ)) :=
  Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) S.val

private def read (p : ℤ × ℤ →ₐ[ℤ] ℤ) : ℚ ⊗[ℤ] (ℤ × ℤ) →ₐ[ℚ] ℚ :=
  (Algebra.TensorProduct.rid ℤ ℚ ℚ).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) p)

private theorem eight_congruent : ((8, 0) : ℤ × ℤ) ∈ tower 3 := by
  change ((8 : ℤ) : ZMod 8) = ((0 : ℤ) : ZMod 8)
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub 8 0 8).mpr
  exact ⟨-1, by norm_num⟩

example : ((8, 0) : ℤ × ℤ) ∉ tower 4 := by
  intro h
  change ((8 : ℤ) : ZMod 16) = ((0 : ℤ) : ZMod 16) at h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 8 0 16).mp h
  omega

/-- The nonzero pair `(7,7)` satisfies the congruence at every stage. -/
example : ((7, 7) : ℤ × ℤ) ∈ common := by
  apply Algebra.mem_iInf.mpr
  intro n
  change ((7 : ℤ) : ZMod (2 ^ n)) = ((7 : ℤ) : ZMod (2 ^ n))
  rfl

/-- Membership in the actual intersection would force equality of the two residues modulo 16. -/
example : ((8, 0) : ℤ × ℤ) ∉ common := by
  intro h
  have hfour : ((8, 0) : ℤ × ℤ) ∈ tower 4 := Algebra.mem_iInf.mp h 4
  change ((8 : ℤ) : ZMod 16) = ((0 : ℤ) : ZMod 16) at hfour
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 8 0 16).mp hfour
  omega

private def source : ℚ ⊗[ℤ] tower 3 := (1 / 8 : ℚ) ⊗ₜ[ℤ] ⟨(8, 0), eight_congruent⟩

private def marker : ℚ ⊗[ℤ] (ℤ × ℤ) := (1 : ℚ) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ)

/-- Read both projections directly on the usual rational tensor and on the explicit local
preimage, without transferring the values along the equality of tensors. -/
example : inclusion (tower 3) source = marker ∧
    read first (inclusion (tower 3) source) = 1 ∧
    read second (inclusion (tower 3) source) = 0 ∧
    read first marker = 1 ∧ read second marker = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (1 / 8 : ℚ) ⊗ₜ[ℤ] ((8, 0) : ℤ × ℤ) = marker
    have h : ((8, 0) : ℤ × ℤ) = (8 : ℤ) • ((1, 0) : ℤ × ℤ) := rfl
    rw [h, TensorProduct.tmul_smul]
    have hs : (8 : ℤ) • (1 / 8 : ℚ) = 1 := by norm_num [Algebra.smul_def]
    exact congrArg (fun q : ℚ ↦ q ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ)) hs
  · change (8 : ℤ) • (1 / 8 : ℚ) = 1
    norm_num [Algebra.smul_def]
  · change (0 : ℤ) • (1 / 8 : ℚ) = 0
    exact zero_smul _ _
  · change (1 : ℤ) • (1 : ℚ) = 1
    exact one_smul _ _
  · change (0 : ℤ) • (1 : ℚ) = 0
    exact zero_smul _ _

private theorem common_reads (z : ℚ ⊗[ℤ] common) :
    read first (inclusion common z) = read second (inclusion common z) := by
  induction z using TensorProduct.inductionOn with
  | tmul q a =>
    have h : a.val ∈ first.equalizer second := by
      rw [← Subalgebra.iInf_powTwoCongruence]
      exact a.property
    exact congrArg (fun x : ℤ ↦ x • q) h
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Equal coordinates on the intersection preclude the displayed marker. -/
example : marker ∉ (inclusion common).range := by
  rintro ⟨z, hz⟩
  have h := common_reads z
  change inclusion common z = marker at hz
  rw [hz] at h
  change (1 : ℤ) • (1 : ℚ) = (0 : ℤ) • (1 : ℚ) at h
  simp at h

example : marker ∈ ⨅ n, (inclusion (tower n)).range :=
  Subalgebra.flat_tensor_intersection_counterexample.2.1

end FlatInfiniteIntersectionsTests
