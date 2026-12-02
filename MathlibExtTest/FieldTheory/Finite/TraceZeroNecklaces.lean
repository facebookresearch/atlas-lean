/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import MathlibExt.FieldTheory.Finite.TraceZeroNecklaces

open MetaMathlibExt

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem trace_zero_iff_zero_or_one (z : GaloisField 2 2) :
    Algebra.trace (ZMod 2) (GaloisField 2 2) z = 0 ↔ z = 0 ∨ z = 1 := by
  have htrace : algebraMap (ZMod 2) (GaloisField 2 2)
      (Algebra.trace (ZMod 2) (GaloisField 2 2) z) = z + z ^ 2 := by
    simpa [GaloisField.finrank 2 (by decide : (2 : ℕ) ≠ 0), Nat.card_zmod,
      Finset.sum_range_succ] using FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) _ z
  have hfactor : z + z ^ 2 = z * (z - 1) := by
    rw [mul_sub, ← pow_two, mul_one, CharTwo.sub_eq_add, add_comm]
  rw [← (algebraMap (ZMod 2) (GaloisField 2 2)).injective.eq_iff, map_zero, htrace,
    hfactor, mul_eq_zero, sub_eq_zero]

-- Independently count the two singleton orbits by factoring the quadratic trace equation.
private theorem card_quadratic_traceZero_orbits :
    Set.ncard {O : Set (GaloisField 2 2) | ∃ z, Algebra.trace (ZMod 2) (GaloisField 2 2) z = 0 ∧
        O = Set.range (fun σ : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2 => σ z)} = 2 := by
  have h0 : Set.range (fun σ : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2 => σ 0) = {0} := by
    simp
  have h1 : Set.range (fun σ : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2 => σ 1) = {1} := by
    simp
  have h : {O : Set (GaloisField 2 2) | ∃ z, Algebra.trace (ZMod 2) (GaloisField 2 2) z = 0 ∧
        O = Set.range (fun σ : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2 => σ z)} = {{0}, {1}} := by
    ext O
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases (trace_zero_iff_zero_or_one z).mp hz with rfl | rfl
      · exact Or.inl h0
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · exact ⟨0, map_zero _, h0.symm⟩
      · exact ⟨1, (trace_zero_iff_zero_or_one 1).mpr (Or.inr rfl), h1.symm⟩
  rw [h, Set.ncard_pair (by simp)]

-- A zero-sum one-letter necklace has the single representative `(0)`.
example : Set.ncard {O : Set (Fin 1 → ZMod 2) | ∃ a, (∑ i, a i) = 0 ∧
    O = tupleRotationOrbit a} = 1 := by
  have h : {O : Set (Fin 1 → ZMod 2) | ∃ a, (∑ i, a i) = 0 ∧ O = tupleRotationOrbit a} =
      {tupleRotationOrbit (0 : Fin 1 → ZMod 2)} := by
    ext O
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' : a = 0 := by
        funext i
        rw [Subsingleton.elim i (0 : Fin 1)]
        simpa only [Fin.sum_univ_one, Pi.zero_apply] using ha
      rw [ha']
    · rintro rfl
      exact ⟨0, by simp, rfl⟩
  rw [h, Set.ncard_singleton]

-- The public theorem transports the quadratic count to the two zero-sum binary necklaces.
example : Set.ncard {O : Set (Fin 2 → ZMod 2) | ∃ a, (∑ i, a i) = 0 ∧
    O = tupleRotationOrbit a} = 2 := by
  let := Fintype.ofFinite (GaloisField 2 2)
  rw [← card_traceZero_conjClasses (ZMod 2) (GaloisField 2 2) 2 (GaloisField.finrank 2 (by decide))]
  exact card_quadratic_traceZero_orbits
