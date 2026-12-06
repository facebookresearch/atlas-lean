/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ErdosProblem1102SlowSquarefreeTranslates

open MathlibExt.NumberTheory.ErdosProblem1102Wanted

-- The first two shift conditions give residue 7 modulo 36. The initial 0 is
-- outside that residue class; the later terms are 7, 43, 79, and so on.
private def sample : ℕ → ℕ
  | 0 => 0
  | j + 1 => 36 * j + 7

example : StrictMono sample := by
  apply strictMono_nat_of_lt_succ
  intro j
  cases j <;> simp [sample]

example (j : ℕ) : (sample j : ℝ) / j ≤ 36 := by
  have hbound : sample j ≤ 36 * j := by
    cases j with
    | zero => simp [sample]
    | succ k => simp only [sample]; omega
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  rw [div_le_iff₀ (Nat.cast_pos.mpr hj)]
  exact_mod_cast hbound

-- Zero is the only value of the sample that gives squarefree sums for shifts 1 and 2.
example : Squarefree (1 + sample 0) ∧ Squarefree (2 + sample 0) := by
  simpa [sample] using Nat.prime_two.squarefree

example (j : ℕ) : ¬ Squarefree (1 + sample (j + 1)) ∧ ¬ Squarefree (2 + sample (j + 1)) := by
  constructor
  · intro h
    refine Nat.squarefree_iff_prime_squarefree.mp h 2 Nat.prime_two ⟨9 * j + 2, ?_⟩
    simp [sample]
    omega
  · intro h
    refine Nat.squarefree_iff_prime_squarefree.mp h 3 (by decide) ⟨4 * j + 1, ?_⟩
    simp [sample]
    omega

-- The isolated dip tests the bound at index two, not just along the tail.
private def dipRate (j : ℕ) : ℕ := if j = 2 then 1 else j + 2

example : ¬ Monotone dipRate := by
  intro h
  have h12 := h (show (1 : ℕ) ≤ 2 by decide)
  norm_num [dipRate] at h12

example : ∃ A : ℕ → ℕ, StrictMono A ∧ HasPropertyP (Set.range A) ∧
    A 0 = 0 ∧ A 1 = 1 ∧ A 2 = 2 := by
  have hf : Filter.Tendsto dipRate Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_atTop.mpr
    intro k
    refine ⟨max k 3, fun j hj => ?_⟩
    have hj2 : j ≠ 2 := by omega
    simp only [dipRate, ite_eq_right hj2]
    omega
  have hpos (j : ℕ) : dipRate j ≠ 0 := by
    by_cases hj : j = 2 <;> simp [dipRate, hj]
  obtain ⟨A, hmono, hP, hbound⟩ :=
    arbitrarilySlowP_iff_mul_bound.mp arbitrarilySlowP_holds dipRate hf hpos
  have hle : A 2 ≤ 2 := by
    simpa [dipRate] using hbound 2 (by decide)
  have h01 : A 0 < A 1 := hmono (by decide)
  have h12 : A 1 < A 2 := hmono (by decide)
  exact ⟨A, hmono, hP, by omega, by omega, by omega⟩

-- A finite set satisfies the property at every positive shift, regardless of its squarefree hits.
example : HasPropertyP ({0, 1, 7} : Set ℕ) := by
  have h : ({0, 1, 7} : Set ℕ).Finite := by simp
  exact hasPropertyP_iff_finite_succ_shift.mpr fun _ ↦ h.subset fun _ ha ↦ ha.1

-- At shift one, every prime contributes its predecessor to the squarefree hits of the full set.
example : ¬ HasPropertyP (Set.univ : Set ℕ) := by
  intro h
  have hs := hasPropertyP_iff_finite_succ_shift.mp h 0
  apply Nat.infinite_setOfPred_prime
  refine hs.of_injOn (f := fun p : ℕ ↦ p - 1) ?_ ?_
  · intro p hp
    have hp1 : 1 ≤ p := (show p.Prime from hp).one_lt.le
    have heq : 0 + 1 + (p - 1) = p := by omega
    exact ⟨Set.mem_univ _, heq.symm ▸ (show p.Prime from hp).squarefree⟩
  · intro p hp q hq heq
    have hp1 : 1 ≤ p := (show p.Prime from hp).one_lt.le
    have hq1 : 1 ≤ q := (show q.Prime from hq).one_lt.le
    change p - 1 = q - 1 at heq
    omega

-- With cutoff 2, square divisors 4, 9 and 25 occupy different rows and columns.
-- The value 9 occurs twice, so counting distinct values would miss a pair.
open Finset in
example : (({7, 8, 23} : Finset ℕ) ×ˢ Icc 1 3).filter (fun (a, h) ↦ 4 ∣ a + h) =
    {(7, 1), (23, 1)} := by decide

open Finset in
example : (({7, 8, 23} : Finset ℕ) ×ˢ Icc 1 3).filter
    (fun (a, h) ↦ 9 ∣ a + h ∨ 25 ∣ a + h) = {(7, 2), (8, 1), (23, 2)} := by decide

open Finset in
example : (({7, 8, 23} : Finset ℕ) ×ˢ Icc 1 3).filter
    (fun p ↦ Squarefree (p.1 + p.2)) = {(7, 3), (8, 2), (8, 3), (23, 3)} := by
  simp_rw [Nat.squarefree_iff_minSqFac]
  decide +kernel

-- Square-indexed subsequences of property-P sequences have property P and zero density.
-- Here the limit follows directly from `A (j * j) ≥ j * j`, not the general theorem.
open Filter in
example {A : ℕ → ℕ} (hmono : StrictMono A) (hP : HasPropertyP (Set.range A)) :
    HasPropertyP (Set.range fun j ↦ A (j * j)) ∧
      Tendsto (fun j : ℕ ↦ (A (j * j) : ℝ) / j) atTop atTop := by
  constructor
  · apply hasPropertyP_iff_finite_succ_shift.mpr
    intro h
    refine (hasPropertyP_iff_finite_succ_shift.mp hP h).subset ?_
    rintro _ ⟨⟨j, rfl⟩, hsf⟩
    exact ⟨Set.mem_range_self (j * j), hsf⟩
  · apply tendsto_atTop_atTop.mpr
    intro r
    obtain ⟨K, hK⟩ := exists_nat_ge r
    refine ⟨max K 1, fun j hj ↦ hK.trans ?_⟩
    have hjK : K ≤ j := (le_max_left _ _).trans hj
    have hjpos : 0 < j := (le_max_right _ _).trans hj
    apply (le_div_iff₀ (Nat.cast_pos.mpr hjpos : (0 : ℝ) < j)).mpr
    exact_mod_cast (Nat.mul_le_mul_right j hjK).trans (hmono.id_le (j * j))

example {A : ℕ → ℕ} (hmono : StrictMono A) (hP : HasPropertyP (Set.range A)) :
    ∃ J : ℕ, ∀ j ≥ J, 2 * j ≤ A j :=
  densityZeroOfP_iff_eventually_mul_le.mp densityZeroOfP_holds A hmono hP 2
