/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Enumerative.AperiodicProductNecklace
import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbitPeriod

/-! # Tests for the count of aperiodic necklaces with a prescribed product set -/

open Function MetaMathlibExt
open scoped ArithmeticFunction.Moebius

private abbrev C₂ := Multiplicative (ZMod 2)

-- An identity-product pair over C₂ is constant, hence its rotation orbit has size one.
-- This guards the exponent n / d: the correct sum is (-2 + 2) / 2 = 0;
-- substituting n for that exponent would give (-2 + 4) / 2 = 1.
private theorem card_c₂_identity_aperiodic :
    Set.ncard {O : Set (Fin 2 → C₂) | ∃ x, (List.ofFn x).prod ∈ ({1} : Set C₂) ∧
      O = tupleRotationOrbit x ∧ O.ncard = 2} = 0 := by
  rw [Set.ncard_eq_zero]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro O hO
  obtain ⟨x, hx, rfl, hcard⟩ := hO
  have hprod : x 0 * x 1 = 1 := by
    simpa [List.ofFn_succ, Fin.succ_zero_eq_one] using hx
  have hs : ∀ a : C₂, a * a = 1 := by decide
  have hconst : x 0 = x 1 := mul_left_cancel ((hs (x 0)).trans hprod.symm)
  have hfixed : IsFixedPt (fun y : Fin 2 → C₂ => y ∘ finRotate 2) x := by
    show x ∘ finRotate 2 = x
    funext i
    fin_cases i
    · exact hconst.symm
    · exact hconst
  rw [ncard_tupleRotationOrbit_eq_minimalPeriod, minimalPeriod_eq_one_iff_isFixedPt.mpr hfixed]
    at hcard
  exact (by decide : (1 : ℕ) ≠ 2) hcard

-- Client: the divisor sum, with the exponent n / d, gives the independently verified count.
example : (1 / 2 : ℚ) * ∑ d ∈ (2 : ℕ).divisors, (μ (2 / d) : ℚ) *
    (Set.ncard {a : C₂ | a ^ (2 / d) ∈ ({1} : Set C₂)} : ℚ) *
      (Fintype.card C₂ : ℚ) ^ (d - 1) = 0 := by
  have hK : ∀ g k : C₂, k ∈ ({1} : Set C₂) → g * k * g⁻¹ ∈ ({1} : Set C₂) := by
    intro g k hk
    rw [Set.mem_singleton_iff] at hk ⊢
    simp [hk]
  have h := (aperiodic_productInNecklace_count C₂ {1} hK 2 (by decide)).symm.trans
    (congrArg (fun k : ℕ => (k : ℚ)) card_c₂_identity_aperiodic)
  simpa only [Nat.cast_ofNat, Nat.cast_zero] using h

private lemma identity_divisor_sum_c₂ : (1 / 2 : ℚ) * ∑ d ∈ (2 : ℕ).divisors,
    (μ (2 / d) : ℚ) * (Fintype.card {g : C₂ // g ^ (2 / d) = 1} : ℚ) *
      (Fintype.card C₂ : ℚ) ^ (d - 1) = 0 := by
  have hd : (2 : ℕ).divisors = {1, 2} := by decide
  have hs (g : C₂) : g ^ 2 = 1 := (by decide : ∀ a : C₂, a ^ 2 = 1) g
  have h₂ : Fintype.card {g : C₂ // g ^ 2 = 1} = Fintype.card C₂ :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv hs)
  have h₁ : Fintype.card {g : C₂ // g = 1} = 1 := Fintype.card_subtype_eq 1
  rw [hd, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num [h₂, h₁, ArithmeticFunction.moebius_apply_prime Nat.prime_two, ZMod.card]

-- Check the divisor sum independently, then exercise the theorem against the orbit count.
example : (Set.ncard {O : Set (Fin 2 → C₂) | ∃ x, (List.ofFn x).prod = 1 ∧
      O = tupleRotationOrbit x ∧ O.ncard = 2} : ℚ) = 0 :=
  (aperiodic_identityProductNecklace_count C₂ 2 (by decide)).trans identity_divisor_sum_c₂

private def alternating : Fin 4 → C₂ :=
  ![1, Multiplicative.ofAdd 1, 1, Multiplicative.ofAdd 1]

private abbrev rotate (x : Fin 4 → C₂) := x ∘ finRotate 4

-- Two steps return this tuple to its start, so only zero and one steps need checking.
private lemma orbit_pair (x : Fin 4 → C₂) (hx : IsPeriodicPt rotate 2 x) :
    tupleRotationOrbit x = {x, rotate x} := by
  have hiter (m : ℕ) : rotate^[m] x = x ∘ ⇑(finRotate 4 ^ m) :=
    iterate_comp_finRotate (entries := id) (fun _ => rfl) m x
  ext y
  rw [mem_tupleRotationOrbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨m, rfl⟩
    rw [← hiter, ← hx.iterate_mod_apply m]
    have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hm with hm | hm
    · exact Or.inl (by simp [hm])
    · exact Or.inr (by simp [hm])
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [rotate]⟩

-- Of the 16 tuples, only the two alternating tuples have period 2 but not period 1.
-- They rotate into one another, giving one orbit, and their products are both one.
private lemma card_c₂_identity_period_two :
    Set.ncard {O : Set (Fin 4 → C₂) | ∃ x, (List.ofFn x).prod = 1 ∧
      O = tupleRotationOrbit x ∧ O.ncard = 2} = 1 := by
  have hcases : ∀ x : Fin 4 → C₂, rotate (rotate x) = x → rotate x ≠ x →
      x = alternating ∨ x = rotate alternating := by decide
  have hfixed : IsPeriodicPt rotate 2 alternating := by
    change rotate (rotate alternating) = alternating
    decide
  have hnot : ¬IsFixedPt rotate alternating := by
    change rotate alternating ≠ alternating
    decide
  have hcard : (tupleRotationOrbit alternating).ncard = 2 := by
    rw [ncard_tupleRotationOrbit_eq_minimalPeriod]
    have hdiv := hfixed.minimalPeriod_dvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
    · exact (hnot (minimalPeriod_eq_one_iff_isFixedPt.mp h)).elim
    · exact h
  have hrot : tupleRotationOrbit (rotate alternating) = tupleRotationOrbit alternating := by
    have hcycle : rotate (rotate alternating) = alternating := hfixed
    have hfixed' : IsPeriodicPt rotate 2 (rotate alternating) := by
      change rotate (rotate (rotate alternating)) = rotate alternating
      rw [hcycle]
    rw [orbit_pair _ hfixed', orbit_pair _ hfixed, hcycle, Set.pair_comm]
  apply Set.ncard_eq_one.mpr
  refine ⟨tupleRotationOrbit alternating, ?_⟩
  ext O
  constructor
  · rintro ⟨x, _, rfl, hx⟩
    rw [ncard_tupleRotationOrbit_eq_minimalPeriod] at hx
    change minimalPeriod rotate x = 2 at hx
    have h₂ : IsPeriodicPt rotate 2 x := hx ▸ isPeriodicPt_minimalPeriod rotate x
    have h₁ : rotate x ≠ x := fun hf => by
      have hs := minimalPeriod_eq_one_iff_isFixedPt.mpr (show IsFixedPt rotate x from hf)
      exact (by decide : (2 : ℕ) ≠ 1) (hx.symm.trans hs)
    rcases hcases x h₂ h₁ with h | h
    · simp [h]
    · simp [h, hrot]
  · intro h
    rw [Set.mem_singleton_iff.mp h]
    exact ⟨alternating, by decide, rfl, hcard⟩

example : (1 / 2 : ℚ) * ∑ d ∈ (2 : ℕ).divisors, (μ (2 / d) : ℚ) *
    (Fintype.card {g : C₂ // g ^ (4 / d) = 1} : ℚ) * (Fintype.card C₂ : ℚ) ^ (d - 1) = 1 := by
  have h := (identityProductNecklace_count_smallestPeriod C₂ 4 2 (by decide) (by decide)).symm
    |>.trans (congrArg (fun k : ℕ => (k : ℚ)) card_c₂_identity_period_two)
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h
