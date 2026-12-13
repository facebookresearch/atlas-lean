/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianSumRCyclePermCycleCountEq
import Mathlib.Tactic.NormNum

/-!
# Tests for the excedance and cycle polynomial of permutations with all cycles of one length

These applications check the empty permutation, sizes or cycle counts that do not match the
cycle length, transpositions (`r = 2`, where `A_1(x) = 1`), and the two three-cycles.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 24 (`jis-2025-25.5.7-cor-24`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.SumRCyclePermCycleCountEq

open MetaMathlibExt

variable {R : Type*} [CommRing R]

/-- The empty permutation has no cycle and no excedance, for every cycle length. -/
example (x q : R) {r : ℕ} (hr : 2 ≤ r) :
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin 0) => IsRCyclePerm r 0 σ ∧ cycleQuotientCount σ = 0),
      x ^ excedanceCount 0 σ * q ^ cycleQuotientCount σ = 1 := by
  rw [sum_rCyclePerm_cycleCount_eq x q r 0 0 hr]
  simp

/-- On no points there is no permutation with a positive number of cycles. -/
example (x q : R) {r k : ℕ} (hr : 2 ≤ r) (hk : 0 < k) :
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin 0) => IsRCyclePerm r 0 σ ∧ cycleQuotientCount σ = k),
      x ^ excedanceCount 0 σ * q ^ cycleQuotientCount σ = 0 := by
  rw [sum_rCyclePerm_cycleCount_eq x q r 0 k hr, ite_eq_right]
  intro h
  have := Nat.mul_le_mul hk (by omega : 1 ≤ r)
  omega

/-- When the cycle length does not divide the number of points, the sum vanishes for every
number of cycles. -/
example (x q : R) {r n : ℕ} (hr : 2 ≤ r) (hn : ¬ r ∣ n) (k : ℕ) :
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = k),
      x ^ excedanceCount n σ * q ^ cycleQuotientCount σ = 0 := by
  rw [sum_rCyclePerm_cycleCount_eq x q r n k hr, ite_eq_right]
  rintro rfl
  exact hn (Dvd.intro_left k rfl)

/-- A divisible number of points with the wrong number of cycles also gives `0`: the products
of two disjoint transpositions of four points have two cycles, not one. -/
example (x q : R) :
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin 4) => IsRCyclePerm 2 4 σ ∧ cycleQuotientCount σ = 1),
      x ^ excedanceCount 4 σ * q ^ cycleQuotientCount σ = 0 := by
  rw [sum_rCyclePerm_cycleCount_eq x q 2 4 1 (by decide), ite_eq_right (by decide)]

private theorem sum_perm_one (x : R) :
    ∑ σ : Equiv.Perm (Fin 1), x ^ excedanceCount 1 σ = 1 := by
  rw [Fintype.sum_unique]
  simp [excedanceCount]

/-- For transpositions (`r = 2`), every cycle has exactly one excedance, and there are
`(2k)! / (2^k k!)` perfect matchings of `2k` points. -/
example (x q : R) (k : ℕ) :
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin (k * 2)) => IsRCyclePerm 2 (k * 2) σ ∧ cycleQuotientCount σ = k),
      x ^ excedanceCount (k * 2) σ * q ^ cycleQuotientCount σ =
    (((2 * k).factorial / (2 ^ k * k.factorial) : ℕ) : R) * x ^ k * q ^ k := by
  rw [sum_rCyclePerm_cycleCount_eq x q 2 (k * 2) k le_rfl, ite_eq_left rfl, sum_perm_one]
  simp [Nat.factorial_two]

/-- The three perfect matchings of four points each have two excedances and two cycles. -/
example (x q : R) :
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin 4) => IsRCyclePerm 2 4 σ ∧ cycleQuotientCount σ = 2),
      x ^ excedanceCount 4 σ * q ^ cycleQuotientCount σ = 3 * x ^ 2 * q ^ 2 := by
  rw [sum_rCyclePerm_cycleCount_eq x q 2 4 2 (by decide), ite_eq_left (by decide), sum_perm_one]
  norm_num [Nat.factorial]

/-- The two three-cycles of three points have one and two excedances. -/
example (x q : R) :
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin 3) => IsRCyclePerm 3 3 σ ∧ cycleQuotientCount σ = 1),
      x ^ excedanceCount 3 σ * q ^ cycleQuotientCount σ = x * q + x ^ 2 * q := by
  have hsum : (∑ σ : Equiv.Perm (Fin 2), x ^ excedanceCount 2 σ) = 1 + x := by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
        {1, Equiv.swap (0 : Fin 2) 1} := by decide
    have hid : excedanceCount 2 (1 : Equiv.Perm (Fin 2)) = 0 := by decide
    have hswap : excedanceCount 2 (Equiv.swap (0 : Fin 2) 1) = 1 := by decide
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 := by decide
    rw [huniv]
    simp [hne, hid, hswap]
  rw [sum_rCyclePerm_cycleCount_eq x q 3 3 1 (by decide), ite_eq_left (by decide)]
  norm_num [Nat.factorial, hsum]
  ring

end MathlibExtTest.Combinatorics.Enumerative.SumRCyclePermCycleCountEq
