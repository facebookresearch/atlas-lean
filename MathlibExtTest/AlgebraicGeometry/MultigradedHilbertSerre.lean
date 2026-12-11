/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MultigradedHilbertSerre

import Mathlib.Algebra.Field.ZMod

/-!
# Multigraded Hilbert–Serre tests

The rational nodal quotient with its fine grading and a quotient by two variable powers over
`ZMod 5` with weights `2` and `3` have polynomial numerators. The theorem implies that the
coefficients of their numerators vanish above a finite total-degree bound.

Reference: Miller–Sturmfels, *Combinatorial Commutative Algebra*, Chapter 8,
https://doi.org/10.1007/b138602.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.MultigradedHilbertSerre

open MvPolynomial MathlibExt.RingTheory.MultigradedHilbertSeries
open MathlibExt.AlgebraicGeometry.MultigradedHilbertSerre

attribute [local instance] MvPolynomial.weightedGradedAlgebra

private def fine : Fin 2 → (Fin 2 →₀ ℕ) := fun i ↦ Finsupp.single i 1

private instance : Fact (∀ i, fine i ≠ 0) :=
  ⟨fun _ ↦ Finsupp.single_ne_zero.mpr one_ne_zero⟩

private def node : HomogeneousIdeal (weightedHomogeneousSubmodule ℚ fine) :=
  ⟨Ideal.span {X 0 * X 1}, Ideal.homogeneous_span _ _ fun p hp ↦ by
    obtain rfl : p = X 0 * X 1 := Set.mem_singleton_iff.mp hp
    exact ⟨fine 0 + fine 1, (isWeightedHomogeneous_X ℚ fine 0).mul
      (isWeightedHomogeneous_X ℚ fine 1)⟩⟩

example : node.toIdeal ≠ ⊥ ∧ node.toIdeal ≠ ⊤ := by
  have hgen : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ∈ node.toIdeal :=
    Ideal.subset_span (Set.mem_singleton _)
  have hker : node.toIdeal ≤ RingHom.ker
      (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ) := by
    apply Ideal.span_le.mpr
    intro p hp
    obtain rfl : p = X 0 * X 1 := Set.mem_singleton_iff.mp hp
    simp
  constructor
  · intro h
    have hz : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
      simpa only [h, Submodule.mem_bot] using hgen
    exact mul_ne_zero (X_ne_zero 0) (X_ne_zero 1) hz
  · intro h
    have hone : (1 : MvPolynomial (Fin 2) ℚ) ∈ node.toIdeal := by simp [h]
    have hzero := hker hone
    simp at hzero

example : ∃ N : ℕ, ∀ a : Fin 2 →₀ ℕ, N < a.degree →
    MvPowerSeries.coeff a (hilbertSeries fine node * denominator fine) = 0 := by
  obtain ⟨p, hp⟩ := hilbertSerre fine node
  refine ⟨p.totalDegree, fun a ha ↦ ?_⟩
  rw [hp, MvPolynomial.coeff_coe]
  exact coeff_eq_zero_of_totalDegree_lt ha

private def weighted : Fin 2 → (Fin 1 →₀ ℕ) :=
  fun i ↦ Finsupp.single 0 (if i = 0 then 2 else 3)

private instance : Fact (∀ i, weighted i ≠ 0) := ⟨fun i ↦ by
  apply Finsupp.single_ne_zero.mpr
  split_ifs <;> decide⟩

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def truncated : HomogeneousIdeal (weightedHomogeneousSubmodule (ZMod 5) weighted) :=
  ⟨Ideal.span {X 0 ^ 2, X 1 ^ 3}, Ideal.homogeneous_span _ _ fun p hp ↦ by
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact ⟨2 • weighted 0, (isWeightedHomogeneous_X (ZMod 5) weighted 0).pow 2⟩
    · obtain rfl : p = X 1 ^ 3 := Set.mem_singleton_iff.mp hp
      exact ⟨3 • weighted 1, (isWeightedHomogeneous_X (ZMod 5) weighted 1).pow 3⟩⟩

example : truncated.toIdeal ≠ ⊥ ∧ truncated.toIdeal ≠ ⊤ := by
  have hgen : (X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 5)) ∈ truncated.toIdeal :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hker : truncated.toIdeal ≤ RingHom.ker
      (constantCoeff : MvPolynomial (Fin 2) (ZMod 5) →+* ZMod 5) := by
    apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · simp
    · obtain rfl : p = X 1 ^ 3 := Set.mem_singleton_iff.mp hp
      simp
  constructor
  · intro h
    have hz : (X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 5)) = 0 := by
      simpa only [h, Submodule.mem_bot] using hgen
    exact pow_ne_zero 2 (X_ne_zero 0) hz
  · intro h
    have hone : (1 : MvPolynomial (Fin 2) (ZMod 5)) ∈ truncated.toIdeal := by simp [h]
    have hzero := hker hone
    simp at hzero

example : ∃ N : ℕ, ∀ a : Fin 1 →₀ ℕ, N < a.degree →
    MvPowerSeries.coeff a (hilbertSeries weighted truncated * denominator weighted) = 0 := by
  obtain ⟨p, hp⟩ := hilbertSerre weighted truncated
  refine ⟨p.totalDegree, fun a ha ↦ ?_⟩
  rw [hp, MvPolynomial.coeff_coe]
  exact coeff_eq_zero_of_totalDegree_lt ha

end MathlibExtTest.AlgebraicGeometry.MultigradedHilbertSerre
