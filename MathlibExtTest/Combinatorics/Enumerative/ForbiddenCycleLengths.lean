/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ForbiddenCycleLengths
-- Make cycle factorization reducible for the independent finite sums.
import all Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Omitting two nonconsecutive cycle lengths

Use excedance weight two and cycle weight minus one. On four labels, when both two-
and four-cycles are forbidden, the identity and the three-cycles with a fixed point
contribute $1+24$. With only two-cycles forbidden, the four-cycles also occur and contribute
$-26$. Thus including a length in the exclusion set really does remove its cycle polynomial.
-/

namespace MathlibExtTest.ForbiddenCycleLengths

open MetaMathlibExt Finset Equiv PowerSeries

private abbrev allowed (F : Finset ℕ) (n : ℕ) (σ : Perm (Fin n)) :=
  ∀ i : Fin n, (univ.filter (σ.SameCycle i)).card ∉ F

private noncomputable abbrev fourthSum (F : Finset ℕ) : ℤ :=
  ∑ σ ∈ univ.filter (allowed F 4), (2 : ℤ) ^ excedanceCount 4 σ * (-1) ^ cycleQuotientCount σ

private lemma fourth (F : Finset ℕ) : coeff 4 (permExcedanceCycleEGF (allowed F) (2 : ℚ) (-1)) =
    (fourthSum F : ℚ) / 24 := by
  rw [coeff_permExcedanceCycleEGF]
  simp [fourthSum, Nat.factorial, div_eq_mul_inv, mul_comm]

private noncomputable abbrev full := permExcedanceCycleEGF (fun _ _ => True) (2 : ℚ) (-1)

private lemma two_term : ((Nat.factorial 2 : ℚ)⁻¹) •
    (2 * ∑ σ : Perm (Fin (2 - 1)), (2 : ℚ) ^ excedanceCount (2 - 1) σ) = 1 := by
  have v : (∑ σ : Perm (Fin 1), (2 : ℚ) ^ excedanceCount 1 σ) = 1 := by
    exact_mod_cast (show (∑ σ : Perm (Fin 1), (2 : ℕ) ^ excedanceCount 1 σ) = 1 by decide)
  change ((Nat.factorial 2 : ℚ)⁻¹) • (2 * ∑ σ : Perm (Fin 1), (2 : ℚ) ^ excedanceCount 1 σ) = 1
  rw [v]; norm_num [Nat.factorial, smul_eq_mul]

private lemma four_term : ((Nat.factorial 4 : ℚ)⁻¹) •
    (2 * ∑ σ : Perm (Fin (4 - 1)), (2 : ℚ) ^ excedanceCount (4 - 1) σ) = 13 / 12 := by
  have v : (∑ σ : Perm (Fin 3), (2 : ℚ) ^ excedanceCount 3 σ) = 13 := by
    exact_mod_cast (show (∑ σ : Perm (Fin 3), (2 : ℕ) ^ excedanceCount 3 σ) = 13 by decide)
  change ((Nat.factorial 4 : ℚ)⁻¹) • (2 * ∑ σ : Perm (Fin 3), (2 : ℚ) ^ excedanceCount 3 σ) = _
  rw [v]; norm_num [Nat.factorial, smul_eq_mul]

example : coeff 4 (full * subst ((X : PowerSeries ℚ) ^ 2) (exp ℚ)) = -1 / 24 := by
  have h := cycleLengthsNotInEGF_q_eq (2 : ℚ) (-1) {2} (by simp)
  simp only [sum_singleton, two_term, map_one, one_mul, map_neg, neg_one_mul, neg_neg] at h
  rw [← h, fourth]
  have e : fourthSum {2} = -1 := by unfold fourthSum; simp_rw [cycleQuotientCount_eq]; decide
  rw [e]; norm_num

example : coeff 4 (full * subst (X ^ 2 + C (13 / 12 : ℚ) * X ^ 4) (exp ℚ)) = 25 / 24 := by
  have h := cycleLengthsNotInEGF_q_eq (2 : ℚ) (-1) {2, 4} (by simp)
  simp only [sum_insert (show 2 ∉ ({4} : Finset ℕ) by decide), sum_singleton, two_term, four_term,
    map_one, one_mul, map_neg, neg_one_mul, neg_neg] at h
  rw [← h, fourth]
  have e : fourthSum {2, 4} = 25 := by unfold fourthSum; simp_rw [cycleQuotientCount_eq]; decide
  rw [e]; norm_num

end MathlibExtTest.ForbiddenCycleLengths
