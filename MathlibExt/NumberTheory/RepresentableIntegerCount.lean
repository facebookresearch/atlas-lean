/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A logarithmic lower bound for integers representable by unit fractions

We use a dyadic construction. Each odd denominator index in a binary shell gives one set
of distinct unit fractions, whose denominators all have that odd part. A full shell sums
to one quarter, so each four shells represent one further positive integer.

## References

* H. Yokota, [*On number of integers representable as sums of unit fractions*](https://doi.org/10.4153/CMB-1990-037-0),
  Canadian Mathematical Bulletin **33** (1990), §1, p. 235 (a stronger logarithmic bound).

Statement provenance: UnsolvedMath Contributors, record UM-30006820 (`EP-309`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.RepresentableIntegersCountErdosProblem309Wanted

@[expose] public section

open Finset Filter Topology Asymptotics

/-- The positive integers that are sums of distinct unit fractions with denominators in
`{1, …, N}`. -/
def representableIntegers (N : ℕ) : Set ℕ :=
  {m | 0 < m ∧ ∃ S ⊆ Finset.Icc 1 N, ∑ n ∈ S, (1 : ℚ) / n = m}

/-- `F(N)`: the number of such integers (the set is finite, as each element is at most
`∑_{n ≤ N} 1/n`; not proved here). -/
noncomputable def representableCount (N : ℕ) : ℕ :=
  (representableIntegers N).ncard

/-- Erdős Problem 309, second question: `F(N) = o(log N)`. -/
def representableCountLittleO : Prop :=
  (fun N : ℕ => (representableCount N : ℝ)) =o[atTop] fun N : ℕ => Real.log N

-- For each odd d, write d in binary over the common denominator d · 2^J.
private def digits (J d : ℕ) : Finset ℕ :=
  d.bitIndices.toFinset.image fun b ↦ 2 ^ (J - b) * d

private lemma digits_spec {J d : ℕ} (hd : 0 < d) (hJ : d < 2 ^ J) :
    ∑ n ∈ digits J d, (1 : ℚ) / n = 1 / (2 : ℚ) ^ J := by
  have hb {b : ℕ} (h : b ∈ d.bitIndices.toFinset) : b < J :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp h)).trans_lt hJ)
  rw [digits, sum_image (by
    intro b h c h' e
    have hbc := Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.eq_of_mul_eq_mul_right hd e)
    have := hb h; have := hb h'; omega)]
  have hsum : ∑ b ∈ d.bitIndices.toFinset, (2 : ℚ) ^ b = d := by
    exact_mod_cast (List.sum_toFinset (2 ^ ·) (Nat.bitIndices_nodup (n := d))).trans
      (Nat.sum_map_two_pow_bitIndices d)
  calc
    _ = ∑ b ∈ d.bitIndices.toFinset, (2 : ℚ) ^ b / ((d : ℚ) * 2 ^ J) := by
      apply sum_congr rfl
      intro b hb'
      have hpow : (2 : ℚ) ^ (J - b) * 2 ^ b = 2 ^ J := by
        rw [← pow_add, Nat.sub_add_cancel (hb hb').le]
      push_cast
      field_simp
      linear_combination hpow.symm
    _ = _ := by simp only [div_eq_mul_inv, ← sum_mul, hsum]; field_simp

private def oddIndex (j i : ℕ) := 2 * (2 ^ j + i) + 1
private def shell (j : ℕ) : Finset ℕ :=
  (range (2 ^ j)).biUnion fun i ↦ digits (j + 2) (oddIndex j i)

private lemma oddIndex_pos (j i : ℕ) : 0 < oddIndex j i := by unfold oddIndex; omega
private lemma oddIndex_lt {j i : ℕ} (h : i < 2 ^ j) : oddIndex j i < 2 ^ (j + 2) := by
  simp only [oddIndex, pow_add, Nat.reducePow]; omega
private lemma odd_part {j i J v : ℕ} (h : v ∈ digits J (oddIndex j i)) :
    ordCompl[2] v = oddIndex j i := by
  obtain ⟨b, _, rfl⟩ := mem_image.mp h
  exact Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two (by unfold oddIndex; omega)

private lemma shell_sum (j : ℕ) : ∑ n ∈ shell j, (1 : ℚ) / n = 1 / 4 := by
  unfold shell
  rw [sum_biUnion (by
    intro i hi l hl hil
    rw [Function.onFun, disjoint_left]
    intro v hv hw
    apply hil
    have := (odd_part hv).symm.trans (odd_part hw)
    unfold oddIndex at this
    omega)]
  rw [sum_congr rfl (fun i hi ↦ digits_spec (oddIndex_pos j i) (oddIndex_lt (mem_range.mp hi)))]
  simp [pow_add]; field_simp; ring

private lemma shell_mem {j v : ℕ} (hv : v ∈ shell j) :
    0 < v ∧ v ≤ 2 ^ (2 * (j + 2)) ∧ 2 ^ (j + 1) ≤ ordCompl[2] v ∧ ordCompl[2] v < 2 ^ (j + 2) := by
  obtain ⟨i, hi, h⟩ := mem_biUnion.mp hv
  have hodd := odd_part h
  obtain ⟨b, hb, rfl⟩ := mem_image.mp h
  have hd := oddIndex_pos j i
  have hl := oddIndex_lt (mem_range.mp hi)
  rw [hodd]
  refine ⟨Nat.mul_pos (by positivity) hd, ?_, ?_, hl⟩
  · rw [two_mul, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)) hl.le
  · simp only [pow_succ, oddIndex]; omega

private def witness (m : ℕ) := (range (4 * m)).biUnion shell

private lemma witness_sum (m : ℕ) : ∑ n ∈ witness m, (1 : ℚ) / n = m := by
  unfold witness
  rw [sum_biUnion (by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro v hi hj
    have h₁ := (shell_mem hi).2.2
    have h₂ := (shell_mem hj).2.2
    rcases lt_or_gt_of_ne hij with h|h
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show i + 2 ≤ j + 1 by omega); omega
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 2 ≤ i + 1 by omega); omega)]
  simp_rw [shell_sum]
  simp; ring

private lemma witness_subset {m t : ℕ} (hm : m ≤ t) : witness m ⊆ Icc 1 (2 ^ (8 * t + 4)) := by
  intro v hv
  obtain ⟨j, hj, hv⟩ := mem_biUnion.mp hv
  have := mem_range.mp hj
  exact mem_Icc.mpr ⟨(shell_mem hv).1, (shell_mem hv).2.1.trans
    (Nat.pow_le_pow_right (by decide) (by omega))⟩

private lemma finite_representable (N : ℕ) : (representableIntegers N).Finite := by
  apply (Set.finite_Icc 1 N).subset
  rintro m ⟨hm, S, hs, he⟩
  have hu : (m : ℚ) ≤ N := calc
    _ = ∑ n ∈ S, (1 : ℚ) / n := he.symm
    _ ≤ ∑ _n ∈ S, (1 : ℚ) := sum_le_sum (fun n hn ↦ (div_le_one (by
      exact_mod_cast (mem_Icc.mp (hs hn)).1 : (0:ℚ) < n)).mpr (by
        exact_mod_cast (mem_Icc.mp (hs hn)).1))
    _ = S.card := by simp
    _ ≤ N := by exact_mod_cast (show S.card ≤ N by simpa using card_le_card hs)
  exact ⟨hm, by exact_mod_cast hu⟩

private lemma lower_bound (t : ℕ) : t ≤ representableCount (2 ^ (8 * t + 4)) := by
  have h : Set.Icc 1 t ⊆ representableIntegers (2 ^ (8 * t + 4)) := by
    intro m hm
    exact ⟨hm.1, witness m, witness_subset hm.2, witness_sum m⟩
  have hc : (Set.Icc 1 t).ncard = t := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  simpa only [hc, representableCount] using Set.ncard_le_ncard h (finite_representable _)

/--
The number $F(N)$ of positive integers that are sums of distinct unit fractions with
denominators in $\{1, \ldots, N\}$ is not $o(\log N)$ as $N \to \infty$ (Erdős Problem 309,
second question).

The Erdős Problems record (page read 10 December 2026) notes that trivially
$F(N) \le \log N + O(1)$, that Yokota (1997) proved $F(N) \ge \log N - O(\log \log N)$, and that
Croot (1999) proved that every integer at most
$\sum_{n \le N} 1/n - (9/2 + o(1))(\log \log N)^2/\log N$ can be so represented.

Source: T. F. Bloom, Erdős Problem #309, <https://www.erdosproblems.com/309> (page read
10 December 2026).

Source: P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number
theory (1980).

Source: H. Yokota, On number of integers representable as sums of unit fractions, Canad. Math.
Bull. 33 (1990), §1, p. 235, <https://doi.org/10.4153/CMB-1990-037-0> (states that the number of
such integers is at least $(1/2 - \varepsilon(N)) \log N$, where
$\varepsilon(N) = \log \log N / \log N \to 0$).

Source: H. Yokota, On number of integers representable as a sum of unit fractions. II, J. Number
Theory (1997), 162-169.

Source: E. S. Croot III, On some questions of Erdős and Graham about Egyptian fractions,
Mathematika (1999), 359-372.
-/
public theorem representableCountLittleO_refuted : ¬ representableCountLittleO := by
  intro h
  obtain ⟨N, hN⟩ := (h.bound (by norm_num : (0 : ℝ) < 1 / 32)).exists_forall_of_atTop
  let t := N + 1
  have hn : N ≤ 2 ^ (8 * t + 4) := by
    have := Nat.lt_two_pow_self (n := 8 * t + 4)
    dsimp [t] at *; omega
  have hb := hN _ hn
  have hl := lower_bound t
  change ‖(representableCount (2 ^ (8 * t + 4)) : ℝ)‖ ≤
    1 / 32 * ‖Real.log (2 ^ (8 * t + 4) : ℕ)‖ at hb
  push_cast at hb
  rw [Real.log_pow] at hb
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))] at hb
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le N))
  have hl' : (t : ℝ) ≤ representableCount (2 ^ (8 * t + 4)) := by exact_mod_cast hl
  push_cast at hb
  nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (8 : ℝ) * t + 4)]

end
end MathlibExt.NumberTheory.RepresentableIntegersCountErdosProblem309Wanted
