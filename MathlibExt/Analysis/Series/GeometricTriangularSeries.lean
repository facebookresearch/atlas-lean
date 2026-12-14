/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A triangular double series with different iterated sums

The geometric tail after each diagonal entry cancels that entry. In contrast, each column
contains only finitely many terms and leaves a positive residue.
-/

@[expose] public section

open Finset Filter Topology

namespace Real.GeometricTriangularSeries

/-- **Triangular array with geometric upper entries.** For nonnegative integer row and
column indices $k,m$, the real entry $a_{k,m}$ is $1$ on the diagonal, $-(1/2)^{m-k}$ if
$k<m$, and $0$ if $k>m$.

Source: The array is specified in Jiří Lebl, *Basic Analysis II*, v6.3, §11.3, Exercise 11.3.1,
p. 161, https://www.jirka.org/ra/. Both indices are shifted to start at zero. -/
noncomputable def entry (k m : ℕ) : ℝ :=
  if k = m then 1 else if k < m then -(1 / 2 : ℝ) ^ (m - k) else 0

private lemma geom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) using 1
  norm_num

private lemma tail_geom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  simpa [pow_succ] using geom.mul_right (1 / 2 : ℝ)

private lemma tail_entry (k n : ℕ) : entry k (n + (k + 1)) = -(1 / 2 : ℝ) ^ (n + 1) := by
  simp [entry, show k ≠ n + (k + 1) by omega, show k < n + (k + 1) by omega,
    show n + (k + 1) - k = n + 1 by omega]

private lemma row_prefix (k : ℕ) : ∑ m ∈ range (k + 1), entry k m = 1 := by
  rw [sum_range_succ, sum_eq_zero (fun m hm ↦ ?_)]
  · simp [entry]
  · have h := mem_range.mp hm
    simp [entry, Nat.ne_of_gt h, Nat.not_lt.mpr h.le]

/-- **Signed and absolute row sums of the triangular array.** For the real array with
$a_{k,k}=1$, $a_{k,m}=-(1/2)^{m-k}$ for $k<m$ and $a_{k,m}=0$ for $k>m$, each row
$k\ge0$ satisfies $\sum_{m\ge0}a_{k,m}=0$ and $\sum_{m\ge0}|a_{k,m}|=2$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3,
§11.3, Exercise 11.3.1(a,d), p. 161, https://www.jirka.org/ra/. The numerical values are derived
here. -/
theorem row_sums (k : ℕ) : HasSum (entry k) 0 ∧ HasSum (fun m ↦ |entry k m|) 2 := by
  have hpre : ∑ m ∈ range (k + 1), |entry k m| = 1 := by
    rw [sum_range_succ, sum_eq_zero (fun m hm ↦ ?_)]
    · simp [entry]
    · have hm' := mem_range.mp hm
      simp [entry, Nat.ne_of_gt hm', Nat.not_lt.mpr hm'.le]
  constructor
  · apply (hasSum_nat_add_iff' (k + 1)).mp
    simpa [tail_entry, row_prefix] using tail_geom.neg
  · apply (hasSum_nat_add_iff' (k + 1)).mp
    simp only [tail_entry, abs_neg, abs_pow, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ)), hpre]
    convert tail_geom using 1
    norm_num

private lemma sum_backwards (m : ℕ) :
    ∑ k ∈ range m, (1 / 2 : ℝ) ^ (m - k) = 1 - (1 / 2 : ℝ) ^ m := by
  calc
    _ = ∑ k ∈ range m, ((1 / 2 : ℝ) ^ (m - 1 - k)) * (1 / 2 : ℝ) := by
      apply sum_congr rfl
      intro k hk
      have h := mem_range.mp hk
      rw [← pow_succ]; congr 1; omega
    _ = (∑ k ∈ range m, (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) := by rw [← sum_mul, sum_range_reflect]
    _ = _ := by rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring

/-- **Signed and absolute column sums of the triangular array.** Let $a_{k,m}$ equal $1$
on the diagonal, $-(1/2)^{m-k}$ above it ($k<m$), and $0$ below it, with indices starting at
zero. For every $m\ge0$, the column sums are $\sum_{k\ge0}a_{k,m}=2^{-m}$ and
$\sum_{k\ge0}|a_{k,m}|=2-2^{-m}$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3,
§11.3, Exercise 11.3.1(b,e), p. 161, https://www.jirka.org/ra/. The values are derived here
after shifting both indices by one. -/
theorem column_sums (m : ℕ) : HasSum (fun k ↦ entry k m) ((1 / 2 : ℝ) ^ m) ∧
    HasSum (fun k ↦ |entry k m|) (2 - (1 / 2 : ℝ) ^ m) := by
  have hout {k : ℕ} (hk : k ∉ range (m + 1)) : entry k m = 0 := by
    have h : m < k := by simp at hk; omega
    simp [entry, Nat.ne_of_gt h, Nat.not_lt.mpr h.le]
  constructor
  · convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := range (m + 1))
      (fun _ hk ↦ hout hk) using 1
    rw [sum_range_succ]
    have hrow : (∑ k ∈ range m, entry k m) = -(1 - (1 / 2 : ℝ) ^ m) := by
      rw [← sum_backwards, ← sum_neg_distrib]
      apply sum_congr rfl; intro k hk
      have h := mem_range.mp hk; simp [entry, h.ne, h]
    rw [hrow]; simp [entry]
  · convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (f := fun k ↦ |entry k m|)
      (s := range (m + 1)) (fun k hk ↦ by simp [hout hk]) using 1
    rw [sum_range_succ]
    have hrow : (∑ k ∈ range m, |entry k m|) = 1 - (1 / 2 : ℝ) ^ m := by
      rw [← sum_backwards]; apply sum_congr rfl; intro k hk
      have h := mem_range.mp hk; simp [entry, h.ne, h]
    rw [hrow]; simp [entry]; ring

/-- **Order of summation for the geometric triangular array.** Let the real entries be $1$
when $k=m$, $-(1/2)^{m-k}$ when $k<m$, and zero otherwise, for $k,m\ge0$. Summing the
individual row sums gives $\sum_k(\sum_m a_{k,m})=0$, whereas summing the column sums gives
$\sum_m(\sum_k a_{k,m})=2$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3,
§11.3, Exercise 11.3.1(d,e), p. 161, https://www.jirka.org/ra/. The exercise asks for both
orders; their values are derived here. -/
theorem iterated_sums : HasSum (fun k ↦ ∑' m, entry k m) 0 ∧
    HasSum (fun m ↦ ∑' k, entry k m) 2 := by
  constructor
  · exact (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0).congr_fun fun k ↦ (row_sums k).1.tsum_eq
  · exact geom.congr_fun fun m ↦ (column_sums m).1.tsum_eq

/-- **Divergence of the absolute double series.** For the real array $a_{k,m}$ with diagonal
entries $1$, entries $-(1/2)^{m-k}$ for $k<m$, and zero below the diagonal, the sums
$\sum_{k=0}^{N-1}\sum_{m\ge0}|a_{k,m}|$ tend to $+\infty$. The family of absolute values
indexed by all ordered pairs of nonnegative integers is not summable.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3,
§11.3, Exercise 11.3.1(c), p. 161, https://www.jirka.org/ra/. The outer divergence answers (c);
nonsummability over the product index set is derived here. -/
theorem absolute_sums_diverge : Tendsto (fun N ↦ ∑ i ∈ range N, ∑' j, |entry i j|) atTop atTop ∧
    ¬ Summable (fun p : ℕ × ℕ ↦ |entry p.1 p.2|) := by
  constructor
  · have h (i : ℕ) : ∑' j, |entry i j| = 2 := (row_sums i).2.tsum_eq
    simpa [h, nsmul_eq_mul] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by norm_num : 0 < (2 : ℝ))
  · intro hs
    have hd := hs.comp_injective (i := fun n : ℕ ↦ (n, n)) (fun _ _ he ↦ congrArg Prod.fst he)
    simp [Function.comp_def, entry, summable_const_iff] at hd

end Real.GeometricTriangularSeries
