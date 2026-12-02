/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import MathlibExt.Combinatorics.Enumerative.TotienomialCoefficient
public import MathlibExt.NumberTheory.BinomidPartialSum
import Mathlib.Order.Preorder.Finite
import MathlibExt.NumberTheory.LexMinimalExtensionMonoid

/-!
# Nomid coefficients of prime-power sequences

For a prime `p`, use the sequence `p ^ η (i - 1)` associated with a binomid index `η`.
If `η` is the lex-minimal extension of a nonempty prefix, each subsequent row has an inner
nomid coefficient equal to one. An index that is not a lex-minimal extension has infinitely
many rows in which every inner coefficient is an integer multiple of `p`.

## References

* Jonathan Caalim and Yu-ichi Tanaka, *Lexicographically Minimal Extension of a Finite
  Binomid Index*, INTEGERS 24 (2024), Article A53, Corollary 2 (p. 10) and Lemma 1 (p. 5).
* Jonathan Caalim and Yu-ichi Tanaka, *Generalized Binomial Coefficients and the Monoid of
  Lexicographically Minimal Extensions*, INTEGERS 26 (2026), Article A113, pp. 1–14,
  Proposition 1(2) (p. 3). Its converse partial-sum criterion is used in the divisibility proof.
-/

namespace MetaMathlibExt

namespace infinite_setOf_prime_dvd_nomid_of_not_isLexMinimalExtension

private theorem exists_strict_split_row {μ : ℕ → ℕ} (hμ : IsBinomidIndex μ)
    (hlex : ¬ IsLexMinimalExtension μ) (m : ℕ) :
    ∃ n, m < n ∧ ∀ k, 1 ≤ k → k < n →
      (∑ i ∈ Finset.range (n - k), μ i) + (∑ i ∈ Finset.range k, μ i) <
        ∑ i ∈ Finset.range n, μ i := by
  have hsuper (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      (∑ i ∈ Finset.range a, μ i) + (∑ i ∈ Finset.range b, μ i) ≤
        ∑ i ∈ Finset.range (a + b), μ i := by
    have h := (isBinomidIndex_iff_partialSum μ).1.mp hμ b (a + b) hb (by omega)
    rwa [Nat.add_sub_cancel] at h
  by_contra! h
  apply hlex
  refine isLexMinimalExtension_iff_exists_pos.mpr ⟨m + 1, by omega, ?_⟩
  apply (isLexMinimalExtensionOf_iff_forall_lt (by omega)
    (fun a b ha hb _ => hsuper a b ha hb)).mpr
  intro r hr
  refine ⟨fun a b ha hb hab => hab ▸ hsuper a b ha hb, ?_⟩
  obtain ⟨k, hk, hkr, hle⟩ := h r (by omega)
  have hsplit : r - k + k = r := Nat.sub_add_cancel hkr.le
  have hbound := hsuper (r - k) k (by omega) hk
  rw [hsplit] at hbound
  exact ⟨r - k, k, by omega, hk, hsplit, le_antisymm hbound hle⟩

private theorem factorial_pow (μ : ℕ → ℕ) (p n : ℕ) :
    generalizedFactorial (fun i => p ^ μ (i - 1)) n = p ^ (∑ i ∈ Finset.range n, μ i) := by
  rw [generalizedFactorial_eq_prod_range]
  simp only [Nat.add_sub_cancel, Finset.prod_pow_eq_pow_sum]

end infinite_setOf_prime_dvd_nomid_of_not_isLexMinimalExtension

open infinite_setOf_prime_dvd_nomid_of_not_isLexMinimalExtension

/-- **Nomid coefficients of binomid indices that are not lex-minimal extensions.** Let
$\mu = (e_1, e_2, \dots)$ be a binomid index such that for no $m$ is $\mu$ the lex-minimal
extension of its first $m$ entries, and let $p$ be a prime. Write $f_i = p^{e_i}$ for $i \ge 1$
and let $[n, k]_f = \frac{f_n f_{n-1} \cdots f_{n-k+1}}{f_k f_{k-1} \cdots f_1}$ be the
$f$-nomid coefficient. Then there are infinitely many natural numbers $n$ such that for every $k$
with $1 \le k < n$ the coefficient $[n, k]_f$ is an integer multiple of $p$.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Corollary 2
(`integers-2024-A53-cor-2`). -/
public theorem infinite_setOf_prime_dvd_nomid_of_not_isLexMinimalExtension
    {μ : ℕ → ℕ} (hμ : IsBinomidIndex μ) (hlex : ¬ IsLexMinimalExtension μ) {p : ℕ}
    (hp : p.Prime) :
    {n : ℕ | ∀ k, 1 ≤ k → k < n → ∃ z : ℤ,
      generalizedBinomialCoefficient (fun i => p ^ μ (i - 1)) k (n - k) =
        (p : ℚ) * z}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨n, hmn, hstrict⟩ :=
    exists_strict_split_row hμ hlex m
  refine ⟨n, ?_, hmn⟩
  intro k hk hkn
  let a := (∑ i ∈ Finset.range k, μ i) + (∑ i ∈ Finset.range (n - k), μ i)
  let b := ∑ i ∈ Finset.range n, μ i
  have hab : a < b := by simpa only [a, b, add_comm] using hstrict k hk hkn
  have hfact (l : ℕ) : generalizedFactorial (fun i => p ^ μ (i - 1)) l ≠ 0 := by
    rw [factorial_pow]
    exact pow_ne_zero _ hp.ne_zero
  refine ⟨(p : ℤ) ^ (b - a - 1), ?_⟩
  apply (generalizedBinomialCoefficient_eq_iff_of_ne_zero k (n - k) (hfact _) (hfact _)).mpr
  rw [Nat.add_sub_of_le hkn.le]
  simp only [factorial_pow, Nat.cast_pow, Int.cast_pow, Int.cast_natCast, ← pow_add]
  change (p : ℚ) ^ b = (p : ℚ) * (p : ℚ) ^ (b - a - 1) * (p : ℚ) ^ a
  rw [← pow_succ', ← pow_add, show b - a - 1 + 1 + a = b by omega]

/-- **Lex-minimal extensions have a nomid coefficient equal to one.** Let $m \ge 1$, let
$\eta = (e_1, e_2, \dots)$ be the lex-minimal extension of its first $m$ entries, and let $p$ be a
prime. Write $f_i = p^{e_i}$ for $i \ge 1$ and, for $1 \le k \le n$, let
$[n, k]_f = \frac{f_n f_{n-1} \cdots f_{n-k+1}}{f_k f_{k-1} \cdots f_1}$ be the $f$-nomid
coefficient, the generalized binomial coefficient of $f$. Then for every $n > m$ there is some $k$
with $1 \le k < n$ and $[n, k]_f = 1$.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Corollary 2
(`integers-2024-A53-cor-2`). -/
public theorem IsLexMinimalExtensionOf.exists_nomid_eq_one {η : ℕ → ℕ} {m : ℕ}
    (hm : 0 < m) (hη : IsLexMinimalExtensionOf η m) {p : ℕ} (hp : p.Prime) {n : ℕ}
    (hn : m < n) :
    ∃ k, 1 ≤ k ∧ k < n ∧
      generalizedBinomialCoefficient (fun i => p ^ η (i - 1)) k (n - k) = 1 := by
  let s (j : ℕ) := ∑ i ∈ Finset.range j, η i
  have hsup : s n = (Finset.Ico 1 n).sup (fun k => s (n - k) + s k) :=
    (isBinomidIndex_iff_partialSum η).2 m hη n hn
  have hne : (Finset.Ico 1 n).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup _ hne (fun k => s (n - k) + s k)
  obtain ⟨hklo, hkhi⟩ := Finset.mem_Ico.mp hk
  have hsplit : s n = s k + s (n - k) := (hsup.trans hkeq).trans (Nat.add_comm ..)
  have hfact (l : ℕ) : generalizedFactorial (fun i => p ^ η (i - 1)) l ≠ 0 := by
    rw [factorial_pow]
    exact pow_ne_zero _ hp.ne_zero
  refine ⟨k, hklo, hkhi, ?_⟩
  apply (generalizedBinomialCoefficient_eq_iff_of_ne_zero k (n - k) (hfact _) (hfact _)).mpr
  rw [Nat.add_sub_of_le hkhi.le]
  simp only [factorial_pow, Nat.cast_pow, one_mul, ← pow_add]
  change (p : ℚ) ^ s n = (p : ℚ) ^ (s k + s (n - k))
  rw [hsplit]

end MetaMathlibExt
