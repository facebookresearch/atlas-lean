/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.NumberTheory.ArithmeticFunction.AbundancyIndex
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounds for the divisor sum and totient when a prime is omitted

For $1 \le j \le k$, consider a product of positive powers of $k$ distinct primes avoiding the
$j$-th prime. Its abundancy index is strictly below its totient ratio, which is bounded above
by the product of the ratios $p/(p-1)$ for the first $k$ primes other than the omitted prime.

## References

* Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
  Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, §2.1, Lemma 1 (p. 3).
  https://math.colgate.edu/~integers/aa86/aa86.pdf
  The last inequality is non-strict, as the first $k$ allowed primes attain equality.
-/

namespace MetaMathlibExt

open scoped Function

private theorem skippedRank_le {k b : ℕ} (r : Fin k → ℕ) (hr : StrictMono r)
    (hb : ∀ i, r i ≠ b) (i : Fin k) : (if (i : ℕ) < b then (i : ℕ) else i + 1) ≤ r i := by
  let e (a : Fin (i.val + 1)) : Fin k := ⟨a.val, by omega⟩
  have he : Function.Injective e := fun _ _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h)
  have hc : i.val + 1 ≤ ((Finset.range (r i + 1)).erase b).card := by
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (r ∘ e)
      (fun a _ => Finset.mem_erase.mpr ⟨hb (e a), Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hr.monotone (show e a ≤ i from Nat.le_of_lt_succ a.isLt)))⟩)
      (hr.injective.comp he).injOn
  by_cases h : b < r i + 1
  · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr h), Finset.card_range] at hc
    split_ifs <;> omega
  · have hle := Finset.card_le_card (Finset.erase_subset b (Finset.range (r i + 1)))
    rw [Finset.card_range] at hle
    split_ifs <;> omega

@[expose] public section

/-- **Bounds for $\sigma(n)/n$ over primes avoiding $p_j$.** For $\ell \ge 1$ let $p_\ell$ be the
$\ell$-th prime, so that $p_1 = 2$. Let $1 \le j \le k$, let $q_1 < \cdots < q_k$ be primes
different from $p_j$, let $\alpha_1, \dots, \alpha_k \ge 1$, and put
$n = \prod_{i=1}^k q_i^{\alpha_i}$. Let $\sigma(n)$ be the sum of the divisors of $n$ and let
$\varphi$ be Euler's totient function. Then
$$
\frac{\sigma(n)}{n} < \prod_{i=1}^k \frac{q_i}{q_i - 1} = \frac{n}{\varphi(n)} \le
\prod_{1 \le \ell \le k + 1,\ \ell \ne j} \frac{p_\ell}{p_\ell - 1}.
$$

The paper prints the last inequality as strict; it is an equality when the $q_i$ are exactly the
first $k$ primes other than $p_j$ (for example $j = k = 1$ and $n = 3$, where both sides are
$3/2$), and the proof ($p_i \le q_i$) gives $\le$.

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Lemma 1
(`integers-2026-A86-lem-1`). -/
public theorem sigma_div_lt_totient_ratio_le_prod_primes (k j : ℕ) (hj : 1 ≤ j)
    (hjk : j ≤ k) (q α : Fin k → ℕ) (hq : StrictMono q) (hqp : ∀ i, (q i).Prime)
    (hqj : ∀ i, q i ≠ Nat.nth Nat.Prime (j - 1)) (hα : ∀ i, 1 ≤ α i) :
    let n := ∏ i, q i ^ α i
    (ArithmeticFunction.sigma 1 n : ℝ) / n < ∏ i, (q i : ℝ) / (q i - 1) ∧
      ∏ i, (q i : ℝ) / (q i - 1) = (n : ℝ) / Nat.totient n ∧
      (n : ℝ) / Nat.totient n ≤
        ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j,
          (Nat.nth Nat.Prime (ℓ - 1) : ℝ) / (Nat.nth Nat.Prime (ℓ - 1) - 1) := by
  classical
  dsimp only
  let p := Nat.nth Nat.Prime
  let r (i : Fin k) := Nat.count Nat.Prime (q i)
  have hpr : ∀ i, p (r i) = q i := fun i => Nat.nth_count (hqp i)
  have hp : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hr : StrictMono r := fun i l hil => hp.lt_iff_lt.mp (by rw [hpr, hpr]; exact hq hil)
  have hrj (i : Fin k) : r i ≠ j - 1 := fun h => hqj i (by rw [← hpr i, h])
  have hq1 (i : Fin k) : (1 : ℝ) < q i := by exact_mod_cast (hqp i).one_lt
  have hp1 (l : ℕ) : (1 : ℝ) < p l := by
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime l).one_lt
  have hcop : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise
      (Nat.Coprime on fun i => q i ^ α i) := by
    intro i _ l _ hil
    exact ((Nat.coprime_primes (hqp i) (hqp l)).mpr (hq.injective.ne hil)).pow _ _
  have hsigma : (ArithmeticFunction.sigma 1 (∏ i, q i ^ α i) : ℝ) / (∏ i, q i ^ α i : ℕ) =
      ∏ i, (q i : ℝ) / (q i - 1) * (1 - 1 / (q i : ℝ) ^ (α i + 1)) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.abundancyIndex_prod _ _ hcop)
    simp only [Rat.cast_prod] at h
    calc
      _ = ∏ i, ((q i ^ α i).abundancyIndex : ℝ) := by
        simpa only [Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply, Rat.cast_div,
          Rat.cast_natCast] using h
      _ = _ := Finset.prod_congr rfl fun i _ => by
        rw [Nat.abundancyIndex_prime_pow_eq _ _ (hqp i)]
        push_cast
        rfl
  have htot : ∀ s : Finset (Fin k), (s : Set (Fin k)).Pairwise (Nat.Coprime on fun i =>
      q i ^ α i) → Nat.totient (∏ i ∈ s, q i ^ α i) = ∏ i ∈ s, Nat.totient (q i ^ α i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      intro hs
      rw [Finset.prod_cons, Finset.prod_cons, Nat.totient_mul, ih]
      · exact hs.mono (by simp)
      · exact Nat.Coprime.prod_right fun l hl =>
          hs (by simp) (by simp [hl]) (fun h => hi (h ▸ hl))
  have heq : (∏ i, (q i : ℝ) / (q i - 1)) =
      (↑(∏ i, q i ^ α i : ℕ) : ℝ) / Nat.totient (∏ i, q i ^ α i) := by
    rw [htot _ hcop, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨a, ha⟩ : ∃ a, α i = a + 1 := ⟨α i - 1, by have := hα i; omega⟩
    rw [ha, Nat.totient_prime_pow_succ (hqp i), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub (hqp i).one_le, Nat.cast_one, pow_succ]
    exact (mul_div_mul_left _ _ (pow_ne_zero _ (by linarith [hq1 i]))).symm
  refine ⟨?_, heq, ?_⟩
  · rw [hsigma]
    refine Finset.prod_lt_prod_of_nonempty₀ (fun i _ => ?_) (fun i _ => ?_) ?_
    · have h := hq1 i
      have hpow : 1 < (q i : ℝ) ^ (α i + 1) := one_lt_pow₀ h (by omega)
      exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_iff₀ (by positivity)).2 (by simpa)))
    · have h := hq1 i
      have hinv : 0 < 1 / (q i : ℝ) ^ (α i + 1) := by positivity
      have hratio : 0 < (q i : ℝ) / (q i - 1) := div_pos (by linarith) (sub_pos.mpr h)
      simpa only [mul_one] using mul_lt_mul_of_pos_left (sub_lt_self 1 hinv) hratio
    · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  · rw [← heq]
    let l (i : Fin k) : ℕ := if i.val + 1 < j then i.val + 1 else i.val + 2
    calc
      (∏ i, (q i : ℝ) / (q i - 1)) ≤ ∏ i, (p (l i - 1) : ℝ) / (p (l i - 1) - 1) := by
        refine Finset.prod_le_prod₀ (fun i _ => by have := hq1 i; positivity) (fun i _ => ?_)
        have hle : p (l i - 1) ≤ q i := by
          rw [← hpr i]
          apply hp.monotone
          have h := skippedRank_le r hr hrj i
          dsimp [l]
          split at h <;> split <;> omega
        have hx := hp1 (l i - 1)
        have hy := hq1 i
        apply (div_le_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr hx)).2
        have hc : (p (l i - 1) : ℝ) ≤ q i := by exact_mod_cast hle
        nlinarith
      _ = _ := by
        refine Finset.prod_bij (fun i _ => l i) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i _
          simp only [l, Finset.mem_erase, Finset.mem_Icc]
          split <;> omega
        · intro i _ a _ h
          apply Fin.ext
          dsimp [l] at h
          split at h <;> split at h <;> omega
        · intro a ha
          simp only [Finset.mem_erase, Finset.mem_Icc] at ha
          by_cases h : a < j
          · refine ⟨⟨a - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp [l]
            split <;> omega
          · refine ⟨⟨a - 2, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp [l]
            split <;> omega

end

end MetaMathlibExt
