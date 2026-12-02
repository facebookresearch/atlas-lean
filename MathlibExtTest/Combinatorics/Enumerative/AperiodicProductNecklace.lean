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
