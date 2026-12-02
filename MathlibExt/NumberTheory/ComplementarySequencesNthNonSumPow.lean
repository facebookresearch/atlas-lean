/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ComplementarySequencesInterleaveFar
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Ring

/-!
# Complementary sequence of sums of powers

For $k > 1$ and $n \ge 1$, the integer $(k+1)$-st root of $(k+1)n$ locates the $n$-th
positive integer missed by the sums $\sum_{i=1}^j i^k$ with $j \ge 1$. We use discrete
power bounds to verify the hypotheses of the large-gap interleaving formula.

## References

* Chai Wah Wu, *Algorithms for Complementary Sequences*, INTEGERS 25 (2025),
  Article A95, pp. 1–26, Section 2.2.5, Theorem 10 (p. 13, third equivalent form),
  and Section 2.2, Corollary 2. https://doi.org/10.5281/zenodo.17535229
* Joachim Lambek and Leo Moser, *Inverse and complementary sequences of natural numbers*,
  American Mathematical Monthly 61 (1954), no. 7, pp. 454–458. Wu credits their iteration
  in Section 2.1, which underlies the interleaving formula.
* The lower power-sum bound and integer-root argument follow the discrete approach to
  `nthNonValue_add_sumPow` in `MathlibExt.NumberTheory.ComplementarySequences`.
-/

namespace MetaMathlibExt

-- Apply Bernoulli's inequality to the k-th power difference before multiplying by j.
-- This saves k times (j + 1) ^ (k - 1) compared to the upper endpoint bound.
private theorem succ_pow_step (k : ℕ) (hk : 1 < k) (j : ℕ) (hj : 1 ≤ j) :
    (j + 1) ^ (k + 1) + (k + 1) + 1 ≤ j ^ (k + 1) + (k + 1) * (j + 1) ^ k := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hb := pow_add_mul_le_add_pow (R := ℤ) (a := (j : ℤ) + 1) (b := -1)
    (by omega) (by omega) (r + 1)
  simp only [Nat.add_sub_cancel, mul_neg_one, add_neg_cancel_right] at hb
  rw [← sub_eq_add_neg] at hb
  have hdiff : (j + 1) ^ (r + 1) ≤ j ^ (r + 1) + (r + 1) * (j + 1) ^ r := by
    exact_mod_cast sub_le_iff_le_add.mp hb
  have hp : 2 ≤ (j + 1) ^ r := by
    calc
      2 = (2 : ℕ) ^ 1 := by simp
      _ ≤ (j + 1) ^ 1 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (j + 1) ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  have hsave : r + 1 + 2 ≤ (r + 1) * (j + 1) ^ r := by
    have hmul := Nat.mul_le_mul_left (r + 1) hp
    rw [Nat.mul_two] at hmul
    omega
  calc
    (j + 1) ^ (r + 1 + 1) + (r + 1 + 1) + 1 =
        (j * (j + 1) ^ (r + 1) + (j + 1) ^ (r + 1)) + (r + 1 + 2) := by
          rw [pow_succ (j + 1) (r + 1)]
          ring
    _ ≤ (j * (j ^ (r + 1) + (r + 1) * (j + 1) ^ r) + (j + 1) ^ (r + 1)) +
        (r + 1) * (j + 1) ^ r :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left j hdiff) _) hsave
    _ = j ^ (r + 1 + 1) + (r + 1 + 1) * (j + 1) ^ (r + 1) := by
      rw [pow_succ j (r + 1), pow_succ (j + 1) r]
      ring

/-- **Integers missed by the sums $1^k + \dots + j^k$.** Let $k > 1$ and $n \ge 1$ be integers,
and let $h = \lfloor ((k+1)n)^{1/(k+1)} \rfloor$. Then the $n$-th smallest positive integer that
is not of the form $\sum_{i=1}^{j} i^k$ with $j \ge 1$ is $n + h - 1$ if
$n \le \sum_{i=1}^{h} (i^k - 1)$, and $n + h$ otherwise.

Source: Chai Wah Wu, *Algorithms for Complementary Sequences*, INTEGERS 25 (2025),
Article A95, Theorem 10 (third equivalent form). -/
public theorem nthNonValue_sumPow (k : ℕ) (hk : 1 < k) (n : ℕ) (hn : 1 ≤ n) :
    let h := Nat.nthRoot (k + 1) ((k + 1) * n)
    nthNonValue (fun j => ∑ i ∈ Finset.Icc 1 j, i ^ k) n =
      if n ≤ ∑ i ∈ Finset.Icc 1 h, (i ^ k - 1) then n + h - 1 else n + h := by
  let S (j : ℕ) := ∑ i ∈ Finset.Icc 1 j, i ^ k
  let H (m : ℕ) := Nat.nthRoot (k + 1) ((k + 1) * m)
  let α (j : ℕ) : ℝ := (j : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
  change nthNonValue S n = if n ≤ ∑ i ∈ Finset.Icc 1 (H n), (i ^ k - 1) then
    n + H n - 1 else n + H n
  have hS (j : ℕ) : S (j + 1) = S j + (j + 1) ^ k :=
    Finset.sum_Icc_succ_top (by omega) _
  have hS1 : S 1 = 1 := by simp [S]
  have hgap (j : ℕ) (_ : 1 ≤ j) : S j + j ≤ S (j + 1) := by
    rw [hS]
    exact Nat.add_le_add_left (calc
      j ≤ j + 1 := Nat.le_succ _
      _ = (j + 1) ^ 1 := (pow_one _).symm
      _ ≤ (j + 1) ^ k := Nat.pow_le_pow_right (by omega) hk.le) _
  have hlower (j : ℕ) : (k + 1) * S j ≤ (j + 1) ^ (k + 1) := by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      rw [hS, Nat.mul_add]
      refine (Nat.add_le_add_right ih _).trans ?_
      simpa using pow_add_mul_le_add_pow (R := ℕ) (a := j + 1) (b := 1)
        (Nat.zero_le _) (Nat.zero_le _) (k + 1)
  -- Each step from j ≥ 1 saves at least one unit, absorbing the deficit at j = 1.
  have hnext (j : ℕ) (hj : 1 ≤ j) (hb : j ^ (k + 1) + (k + 1) * j ≤ (k + 1) * S j + 1) :
      (j + 1) ^ (k + 1) + (k + 1) * (j + 1) ≤ (k + 1) * S (j + 1) := by
    simp only [hS, Nat.mul_add]
    have := succ_pow_step k hk j hj
    omega
  have hupper (j : ℕ) : (j + 2) ^ (k + 1) + (k + 1) * (j + 2) ≤ (k + 1) * S (j + 2) := by
    induction j with
    | zero => exact hnext 1 (by omega) (by simp [hS1, Nat.add_comm])
    | succ j ih => exact hnext (j + 2) (by omega) (ih.trans (Nat.le_succ _))
  have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hfar (m : ℕ) (hm : 2 ≤ m) : (m : ℝ) ≤ S m - α m := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    apply le_sub_comm.mp
    apply (div_le_iff₀ hpos).2
    rw [sub_mul, le_sub_iff_add_le, mul_comm ((j + 2 : ℕ) : ℝ), mul_comm (S (j + 2) : ℝ)]
    exact_mod_cast hupper j
  have hinter (m : ℕ) (hm : 2 ≤ m) : (S (m - 1) : ℝ) ≤ α m ∧ α m ≤ S m := by
    refine ⟨(le_div_iff₀ hpos).2 ?_, sub_nonneg.mp ((Nat.cast_nonneg m).trans (hfar m hm))⟩
    rw [mul_comm]
    have hb := hlower (m - 1)
    rw [show m - 1 + 1 = m by omega] at hb
    exact_mod_cast hb
  have hroot (m : ℕ) (hm : 1 ≤ m) : 1 ≤ H m ∧ α (H m) ≤ m ∧ (m : ℝ) < α (H m + 1) := by
    refine ⟨(Nat.le_nthRoot_iff hk0).2 ?_, (div_le_iff₀ hpos).2 ?_, (lt_div_iff₀ hpos).2 ?_⟩
    · simpa using Nat.mul_le_mul (Nat.succ_pos k) hm
    · rw [mul_comm]
      exact_mod_cast (Nat.pow_nthRoot_le (Or.inl hk0) : H m ^ (k + 1) ≤ (k + 1) * m)
    · rw [mul_comm]
      exact_mod_cast (Nat.lt_pow_nthRoot_add_one hk0 ((k + 1) * m))
  have hsum : (∑ i ∈ Finset.Icc 1 (H n), (i ^ k - 1)) = S (H n) - H n := by
    rw [Finset.sum_tsub_distrib (f := fun i => i ^ k) (g := fun _ => 1) _ (by
      intro i hi
      exact Nat.one_le_pow _ _ (Finset.mem_Icc.mp hi).1)]
    simp [S]
  rw [nthNonValue_eq_interleave_of_le_sub S hS1.ge hgap α hinter H hroot hfar n hn, hsum]
  by_cases hc : n ≤ S (H n) - H n
  · rw [ite_eq_left hc, ite_eq_right (by omega)]
  · rw [ite_eq_right hc, ite_eq_left (by omega)]

end MetaMathlibExt
