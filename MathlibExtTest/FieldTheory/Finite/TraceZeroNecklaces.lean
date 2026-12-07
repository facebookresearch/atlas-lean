/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Normal.Basic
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

-- The trace-zero elements are 0 and 1, both fixed by every automorphism.
private theorem card_quadratic_traceZero_full_orbits :
    Set.ncard {z : GaloisField 2 2 | Algebra.trace (ZMod 2) (GaloisField 2 2) z = 0 ∧
        (Set.range (fun σ : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2 => σ z)).ncard = 2} = 0 := by
  rw [Set.ncard_eq_zero]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨hz, hcard⟩
  rcases (trace_zero_iff_zero_or_one z).mp hz with rfl | rfl <;> simp at hcard

-- A zero-sum binary pair has equal entries, so the one-step rotation fixes it.
example : Set.ncard {a : Fin 2 → ZMod 2 | (∑ i, a i) = 0 ∧
    ∀ l, 0 < l → l < 2 → a ∘ ⇑(finRotate 2 ^ l) ≠ a} = 0 := by
  have hfixed : ∀ a : Fin 2 → ZMod 2, a 0 + a 1 = 0 → a ∘ ⇑(finRotate 2) = a := by decide
  rw [Set.ncard_eq_zero]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro a ⟨hsum, hperiod⟩
  exact hperiod 1 (by decide) (by decide) (by
    simpa only [pow_one] using hfixed a (by simpa only [Fin.sum_univ_two] using hsum))

-- The public theorem transports the independently computed count to aperiodic binary pairs.
example : Set.ncard {a : Fin 2 → ZMod 2 | (∑ i, a i) = 0 ∧
    ∀ l, 0 < l → l < 2 → a ∘ ⇑(finRotate 2 ^ l) ≠ a} = 0 := by
  let := Fintype.ofFinite (GaloisField 2 2)
  rw [← card_traceZero_size_eq (ZMod 2) (GaloisField 2 2) 2 (GaloisField.finrank 2 (by decide))]
  exact card_quadratic_traceZero_full_orbits

local notation "e₀" => (![1, 0] : Fin 2 → ZMod 2)
local notation "e₁" => (![0, 1] : Fin 2 → ZMod 2)

-- Check the entire orbit, not just the membership of a single rotation.
example (b : Fin 2 → ZMod 2) : b ∈ tupleRotationOrbit e₀ ↔ b = e₀ ∨ b = e₁ := by
  constructor
  · intro hb
    obtain ⟨m, rfl⟩ := mem_tupleRotationOrbit_iff.mp hb
    let p := finRotate 2 ^ m
    have hinj : Function.Injective (e₀ ∘ ⇑p) :=
      (show Function.Injective e₀ by decide).comp p.injective
    have hcases : ∀ s t : ZMod 2, s ≠ t →
        (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by decide
    rcases hcases _ _ (hinj.ne (by decide : (0 : Fin 2) ≠ 1)) with h | h
    · left
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    · right
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
  · rintro (rfl | rfl)
    · exact self_mem_tupleRotationOrbit _
    · have hrot : e₀ ∘ ⇑(finRotate 2) = e₁ := by
        funext i
        fin_cases i <;> simp [Function.comp_apply, finRotate_apply]
      rw [← hrot]
      exact comp_finRotate_mem_tupleRotationOrbit _

-- Over the quadratic extension, the full conjugacy class of β is {β, β²}.
example (β z : GaloisField 2 2) :
    minpoly (ZMod 2) β = minpoly (ZMod 2) z ↔ z = β ∨ z = β ^ 2 := by
  let := Fintype.ofFinite (GaloisField 2 2)
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 2)
  have hn := GaloisField.finrank 2 (by decide : (2 : ℕ) ≠ 0)
  have hσ : Function.Surjective (fun i : Fin 2 => σ ^ (i : ℕ)) := by
    intro τ
    obtain ⟨i, hi⟩ :=
      (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod 2) (GaloisField 2 2)).2 τ
    exact ⟨i.cast hn, hi⟩
  have hsq : σ β = β ^ 2 := by simp [σ, ZMod.card]
  constructor
  · intro h
    have hz := (Normal.minpoly_eq_iff_mem_orbit (F := ZMod 2) (GaloisField 2 2)).mp h.symm
    obtain ⟨τ, hτ⟩ := MulAction.mem_orbit_iff.mp hz
    obtain ⟨i, rfl⟩ := hσ τ
    change (σ ^ (i : ℕ)) β = z at hτ
    fin_cases i
    · exact Or.inl (by simpa using hτ.symm)
    · exact Or.inr (by simpa [hsq] using hτ.symm)
  · rintro (rfl | rfl)
    · rfl
    · exact hsq ▸ (minpoly.algEquiv_eq σ β).symm

example [Fintype (GaloisField 2 2)] (β : GaloisField 2 2)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin 2 => β ^ (Fintype.card (ZMod 2) ^ (i : ℕ)))) :
    e₁ ∈ tupleRotationOrbit e₀ ↔
      minpoly (ZMod 2) β = minpoly (ZMod 2) (β ^ 2) := by
  simpa [Fin.sum_univ_two, ZMod.card] using
    normalBasisMap_rotation_iff_conj (ZMod 2) (GaloisField 2 2) 2
      (GaloisField.finrank 2 (by decide)) β hβ e₀ e₁
