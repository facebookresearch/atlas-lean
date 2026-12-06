/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NegRLucasPolynomialSum
import Mathlib.Tactic.Linarith

/-!
# The second explicit sum for negative-order Lucas polynomials

We reindex the first binomial sum by k = n-rj-1. Terms outside the support of the
binomial coefficient vanish; the support maps bijectively to the divisibility-filtered
range in the second form. Source: Abbad and Belbachir, INTEGERS 25 (2025), Article A38,
Theorem 7. The first form and its attribution are in NegRLucasPolynomialSum.
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Explicit sum for the (-r)-Lucas polynomials, second form.** Let $K$ be a field of
characteristic zero, $r \ge 2$, $x \in K$ and $y \in K$ nonzero, and write
$V_n = V^{(-r)}_n(x, y)$ for the companion $(-r)$-Lucas sequence. For every $n \ge 1$, $V_n$ is
the sum of
$$\frac{n}{k+1} \binom{(n-1-r-k)/r}{k} y^{-(n-1-k)/r} (-x)^{k+1}$$
over the integers $k$ with $0 \le k \le \lfloor n/(r+1) \rfloor - 1$ and $r \mid n - k - 1$,
plus $r y^{-n/r}$ when $r \mid n$.

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 7 (`integers-2025-A38-thm-7`). -/
theorem negRLucas_eq_sum' {K : Type*} [Field K] [CharZero K] {r n : ℕ}
    (hr : 2 ≤ r) (hn : 1 ≤ n) (x : K) (y : Kˣ) :
    negRLucas r x y n
      = ∑ k ∈ (Finset.range (n / (r + 1))).filter (fun k => r ∣ n - k - 1),
          (n : K) / (k + 1) * (((n - 1 - r - k) / r).choose k : K) *
            (↑y⁻¹ : K) ^ ((n - 1 - k) / r) * (-x) ^ (k + 1)
        + if r ∣ n then (r : K) * (↑y⁻¹ : K) ^ (n / r) else 0 := by
  classical
  have hr₀ : 0 < r := by omega
  let J := (Finset.Icc 1 (n / r)).filter (fun j => r * j < n)
  let S := J.filter (fun j => n ≤ (r + 1) * j)
  let T := (Finset.range (n / (r + 1))).filter (fun k => r ∣ n - k - 1)
  let f (j : ℕ) : K := (n : K) / ((n : K) - ((r * j : ℕ) : K)) *
    ((j - 1).choose (n - 1 - r * j) : K) * (↑y⁻¹ : K) ^ j * (-x) ^ (n - r * j)
  let g (k : ℕ) : K := (n : K) / (k + 1) * (((n - 1 - r - k) / r).choose k : K) *
    (↑y⁻¹ : K) ^ ((n - 1 - k) / r) * (-x) ^ (k + 1)
  rw [negRLucas_eq_sum hr hn x y]
  change (∑ j ∈ J, f j) + _ = (∑ k ∈ T, g k) + _
  congr 1
  have htrim : ∑ j ∈ J, f j = ∑ j ∈ S, f j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hnot
    have hjn := (Finset.mem_filter.mp hj).2
    have hjpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    have hlarge : (r + 1) * j < n := by
      simpa only [S, Finset.mem_filter, hj, true_and, not_le] using hnot
    have hchoose : j - 1 < n - 1 - r * j := by
      have he : r * j + j < n := by nlinarith
      omega
    simp [f, Nat.choose_eq_zero_of_lt hchoose]
  rw [htrim]
  apply Finset.sum_bij (fun j _ => n - r * j - 1)
  · intro j hj
    obtain ⟨hjJ, hsupport⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjI, hjn⟩ := Finset.mem_filter.mp hjJ
    have hjpos := (Finset.mem_Icc.mp hjI).1
    have he : n = r * j + (n - r * j - 1) + 1 := by omega
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      have hle : (n - r * j - 1 + 1) * (r + 1) ≤ n := by nlinarith
      have hd := (Nat.le_div_iff_mul_le (by omega : 0 < r + 1)).mpr hle
      omega
    · refine ⟨j, ?_⟩
      omega
  · intro j hj j' hj' heq
    have h₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj').1).2
    have hm : r * j = r * j' := by omega
    exact Nat.eq_of_mul_eq_mul_left hr₀ hm
  · intro k hk
    obtain ⟨hkR, hdvd⟩ := Finset.mem_filter.mp hk
    have hkle := (Nat.le_div_iff_mul_le (by omega : 0 < r + 1)).mp
      (show k + 1 ≤ n / (r + 1) from Finset.mem_range.mp hkR)
    have hkn : k < n := by nlinarith
    obtain ⟨j, hj⟩ := hdvd
    have he : n = r * j + k + 1 := by omega
    have hjpos : 1 ≤ j := by nlinarith
    have hkn : k + 1 ≤ j := by nlinarith
    refine ⟨j, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        constructor
        · exact Finset.mem_Icc.mpr ⟨hjpos,
            (Nat.le_div_iff_mul_le hr₀).mpr (by nlinarith)⟩
        · omega
      · nlinarith
    · omega
  · intro j hj
    obtain ⟨hjJ, hsupport⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjI, hjn⟩ := Finset.mem_filter.mp hjJ
    have hjpos := (Finset.mem_Icc.mp hjI).1
    have h₁ : n - r * j - 1 + 1 = n - r * j := by omega
    have h₂ : n - 1 - (n - r * j - 1) = r * j := by omega
    have h₃ : n - 1 - r - (n - r * j - 1) = r * (j - 1) := by
      have hrj : r ≤ r * j := by nlinarith
      rw [Nat.mul_sub_left_distrib]
      omega
    have h₄ : n - 1 - r * j = n - r * j - 1 := by omega
    have hcast : (n : K) - ((r * j : ℕ) : K) = ((n - r * j : ℕ) : K) :=
      (Nat.cast_sub (by omega)).symm
    dsimp only [f, g]
    rw [h₃, Nat.mul_div_cancel_left _ hr₀, h₂, Nat.mul_div_cancel_left _ hr₀, h₄,
      ← Nat.cast_add_one, h₁, hcast]

end MetaMathlibExt
