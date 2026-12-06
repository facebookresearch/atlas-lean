/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KBoxLongAscentMoments
import MathlibExt.Combinatorics.Enumerative.KBoxPathsReturnsMeanVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Long-ascent mean and variance for box paths

Normalize the first two moments by the number of paths. The singleton with `k = n = 1`
is evaluated directly, since the second-moment formula has a zero factor there.
-/

namespace MetaMathlibExt

private theorem longAscent_count_ratio {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (((k + 2) * n - 3).choose (n - 1) : ℚ) * ((k + 2 : ℚ) * n - 2) =
      ((kBoxPaths k n).card : ℚ) * n * ((k + 1 : ℚ) * n - 1) := by
  let m := (k + 2) * n - 3
  have htop : m + 3 = (k + 2) * n := by
    apply Nat.sub_add_cancel
    simpa using Nat.mul_le_mul (show 3 ≤ k + 2 by omega) hn
  have hsub : m + 2 = (k + 2) * n - 1 := by omega
  have hn' : n - 1 + 1 = n := by omega
  have hm : n ≤ m + 2 := by nlinarith
  have hfactor : m + 2 - n = (k + 1) * n - 1 := by
    have : m + 3 = (k + 1) * n + n := by rw [htop]; ring
    omega
  have ha := Nat.add_one_mul_choose_eq m (n - 1)
  rw [hn'] at ha
  have hb := Nat.choose_mul_succ_eq (m + 1) n
  have hc := (card_kBoxPaths hk hn).1
  rw [← hsub] at hc
  have hnat : m.choose (n - 1) * (m + 1) = (kBoxPaths k n).card * n * (m + 2 - n) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < m + 2 by omega)
    calc
      _ = ((m + 1) * m.choose (n - 1)) * (m + 2) := by ac_rfl
      _ = ((m + 1).choose n * (m + 2)) * n := by rw [ha]; ring
      _ = (m + 2).choose n * (m + 2 - n) * n := by rw [hb]
      _ = _ := by rw [← hc]; ring
  have hq := congrArg (fun i : ℕ => (i : ℚ)) hnat
  rw [hfactor] at hq
  have hc₁ : 1 ≤ (k + 1) * n := by nlinarith
  have hmQ : (m : ℚ) + 1 = ((k : ℚ) + 2) * n - 2 := by
    have ht : (m : ℚ) + 3 = ((k : ℚ) + 2) * n := by exact_mod_cast htop
    linarith
  push_cast [Nat.cast_sub hc₁] at hq
  simpa only [hmQ] using hq

/-- **Mean and variance of long ascents in $k$-box paths.** Let $k \ge 1$ and $n \ge 1$. Over the
$k$-box paths of size $n$, taken with equal weight, the mean number of long ascents is
$$
\frac{n((k+1)n-1)}{(k+2)n-2}
$$
and the variance (the mean of the square minus the square of the mean) is
$$
\frac{((k+1)n-1)((k+1)n-2)\,n(n-1)}{((k+2)n-2)^2\,((k+2)n-3)}.
$$

When $k = n = 1$ the variance is $0$, and the last fraction reads $0/0$, which is taken to be $0$.

Source: Zhang and Zhuang, *A Subfamily of Skew Dyck Paths Related to `k`-ary
Trees*, Journal of Integer Sequences 27 (2024), Article 24.2.4, Proposition 18
(`jis-2024-24.2.4-prop-18`). -/
public theorem kBoxPaths_longAscents_mean_variance {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    (∑ w ∈ kBoxPaths k n, (skewLongAscents w : ℚ)) / (kBoxPaths k n).card =
        (n * ((k + 1) * n - 1) : ℚ) / ((k + 2) * n - 2) ∧
      (∑ w ∈ kBoxPaths k n, (skewLongAscents w : ℚ) ^ 2) / (kBoxPaths k n).card -
          ((∑ w ∈ kBoxPaths k n, (skewLongAscents w : ℚ)) / (kBoxPaths k n).card) ^ 2 =
        (((k + 1) * n - 1) * ((k + 1) * n - 2) * n * (n - 1) : ℚ) /
          (((k + 2) * n - 2) ^ 2 * ((k + 2) * n - 3)) := by
  by_cases he : k = 1 ∧ n = 1
  · obtain ⟨rfl, rfl⟩ := he
    have h : skewLongAscents [.U, .U, .D, .L] = 1 := by decide
    norm_num [kBoxPaths_one_one, h]
  let A : ℚ := (kBoxPaths k n).card
  let S : ℚ := ∑ w ∈ kBoxPaths k n, (skewLongAscents w : ℚ)
  let Q : ℚ := ∑ w ∈ kBoxPaths k n, (skewLongAscents w : ℚ) ^ 2
  let M : ℕ := (k + 2) * n - 3
  have hlow : 3 < (k + 2) * n := by
    rcases eq_or_lt_of_le hn with hn | hn
    · subst n
      simp only [Nat.mul_one]; omega
    · nlinarith
  have hlarge : n + 1 ≤ (k + 1) * n ^ 2 := by
    have h := Nat.mul_le_mul (show 2 ≤ k + 1 by omega) (Nat.le_mul_self n)
    nlinarith
  have hcut : 1 ≤ (k + 1) * n ^ 2 - n := by omega
  have hprod : n ≤ (k + 1) * n ^ 2 := by omega
  have hm : n - 1 ≤ M := by
    have : n + 2 ≤ (k + 2) * n := by nlinarith
    dsimp only [M]; omega
  obtain ⟨h₁, h₂⟩ := sum_kBoxPaths_longAscents hk hn
  have hS : S = (M.choose (n - 1) : ℚ) := by
    dsimp only [S, M]; exact_mod_cast h₁
  have hQ : (((k : ℚ) + 2) * n - 3) * Q =
      (((k : ℚ) + 1) * n ^ 2 - n - 1) * S := by
    rw [hS]
    dsimp only [Q, M]
    have h := congrArg (fun i : ℕ => (i : ℚ)) h₂
    push_cast [Nat.cast_sub hlow.le, Nat.cast_sub hcut, Nat.cast_sub hprod] at h
    exact h
  have hAS : S * (((k : ℚ) + 2) * n - 2) = A * n * (((k : ℚ) + 1) * n - 1) := by
    rw [hS]; exact longAscent_count_ratio hk hn
  have hSpos : 0 < S := by rw [hS]; exact_mod_cast Nat.choose_pos hm
  have hpos : 3 < ((k : ℚ) + 2) * n := by exact_mod_cast hlow
  have hA : A ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul] at hAS
    exact (ne_of_gt (mul_pos hSpos (show 0 < ((k : ℚ) + 2) * n - 2 by linarith))) hAS
  have hd : ((k : ℚ) + 2) * n - 2 ≠ 0 := by linarith
  have ht : ((k : ℚ) + 2) * n - 3 ≠ 0 := by linarith
  change S / A = _ ∧ Q / A - (S / A) ^ 2 = _
  have havg : S / A = (n * ((k + 1) * n - 1) : ℚ) / ((k + 2) * n - 2) := by
    apply (div_eq_div_iff hA hd).mpr
    linear_combination hAS
  refine ⟨havg, ?_⟩
  have hsec : Q / A = (((k : ℚ) + 1) * n ^ 2 - n - 1) * (S / A) /
      (((k : ℚ) + 2) * n - 3) := by
    apply (eq_div_iff ht).mpr
    linear_combination hQ / A
  rw [hsec, havg]
  have normalize (a b d t : ℚ) (hd' : d ≠ 0) (ht' : t ≠ 0) :
      a * (b / d) / t - (b / d) ^ 2 = (a * b * d - b ^ 2 * t) / (d ^ 2 * t) := by
    field_simp
  rw [normalize _ _ _ _ hd ht]
  congr 1
  ring

end MetaMathlibExt
