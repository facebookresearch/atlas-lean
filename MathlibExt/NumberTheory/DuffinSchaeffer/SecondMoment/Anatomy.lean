/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated

/-!
# Anatomy of integers: Rankin-type bounds

Bounds for the anatomy lemmas used in the resolution of a minimal counterexample in the proof of
the second moment bound by M. Hauke-Treuer, S. Vazquez and A. Walker (*Proving the Duffin–Schaeffer
conjecture without GCD graphs*, arXiv:2404.15123v2, Lemmas 4.1 and 4.2), in the subset form
obtained from Rankin's trick $\mathbf{1}[x \ge c] \le e^{\lambda(x - c)}$.

* `sum_primeWeight_le` (A1): the weight of the subsets $T$ of a finite set $S$ of primes with
  $\sum_{p \in T,\ p \ge t} 1/p \ge c$, for the weights
  $\prod_{p \in T} \frac1p \prod_{p \in S \setminus T}(1 - \frac1p)$, is at most
  $e^{-\lambda c} \prod_{p \in S,\ p \ge t}(1 + (e^{\lambda/p} - 1)/p)$.
* `card_filter_le` (A2): the number of $m \le K$ with $\sum_{p \mid m,\ p \ge t} 1/p \ge c$ is at
  most $e^{-\lambda c} K \prod_{p \le K,\ p \ge t}(1 + (e^{\lambda/p} - 1)/p)$.
* `rankinProd_le` (A3): for $\lambda = 12t$ these products are at most $\exp(24 e^{12})$.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment

open Finset Real

/-- **The prime reciprocal sum of a set.** For a real $t$ and a finite set $T$ of natural
numbers, `recipSum t T` is $\sum_{p \in T,\ p \ge t} 1/p$. -/
noncomputable def recipSum (t : ℝ) (T : Finset ℕ) : ℝ :=
  ∑ p ∈ T.filter (fun p : ℕ ↦ t ≤ (p : ℝ)), (1 : ℝ) / p

/-- **Rankin's factor.** `rankinFactor t lam p` is $e^{\lambda/p}$ if $p \ge t$ and $1$
otherwise. -/
noncomputable def rankinFactor (t lam : ℝ) (p : ℕ) : ℝ :=
  if t ≤ (p : ℝ) then exp (lam / p) else 1

/-- **Rankin's product.** `rankinProd t lam S` is
$\prod_{p \in S,\ p \ge t} (1 + (e^{\lambda/p} - 1)/p)$, written as the product over all
$p \in S$ of $1 + (\mathrm{rankinFactor}(t, \lambda, p) - 1)/p$ (the factors with $p < t$
equal $1$). -/
noncomputable def rankinProd (t lam : ℝ) (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1 + (rankinFactor t lam p - 1) / p)

/-- For $\lambda \ge 0$, `rankinFactor t lam p` $\ge 1$. -/
theorem one_le_rankinFactor {t lam : ℝ} (hlam : 0 ≤ lam) (p : ℕ) : 1 ≤ rankinFactor t lam p := by
  unfold rankinFactor
  split_ifs
  · exact one_le_exp (div_nonneg hlam (Nat.cast_nonneg p))
  · exact le_rfl

/-- $e^{\lambda \cdot \mathrm{recipSum}(t, T)} =
\prod_{p \in T} \mathrm{rankinFactor}(t, \lambda, p)$. -/
theorem exp_mul_recipSum (t lam : ℝ) (T : Finset ℕ) :
    exp (lam * recipSum t T) = ∏ p ∈ T, rankinFactor t lam p := by
  rw [recipSum, mul_sum, exp_sum, prod_filter]
  refine prod_congr rfl fun p _ ↦ ?_
  unfold rankinFactor
  split_ifs <;> simp [div_eq_mul_inv]

/-- **Rankin's trick.** For $\lambda \ge 0$ and $a \ge 0$,
$\mathbf{1}[c \le x]\, a \le e^{-\lambda c} e^{\lambda x} a$. -/
theorem ite_le_rankin {lam c x a : ℝ} (hlam : 0 ≤ lam) (ha : 0 ≤ a) :
    (if c ≤ x then a else 0) ≤ exp (-(lam * c)) * exp (lam * x) * a := by
  split_ifs with h
  · have : 1 ≤ exp (-(lam * c)) * exp (lam * x) := by
      rw [← exp_add]; exact one_le_exp (by nlinarith)
    nlinarith
  · positivity

/-- **Anatomy lemma (A1)** (Rankin's trick; compare Hauke-Treuer–Vazquez–Walker, arXiv:2404.15123v2,
Lemma 4.1). If every element of $S$ is at least $1$ and $\lambda \ge 0$, then
$\sum_{T \subseteq S,\ \mathrm{recipSum}(t, T) \ge c} \mathrm{primeWeight}(S, T) \le
e^{-\lambda c}\, \mathrm{rankinProd}(t, \lambda, S)$. -/
theorem sum_primeWeight_le {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p) {t lam : ℝ} (hlam : 0 ≤ lam)
    (c : ℝ) :
    ∑ T ∈ S.powerset, (if c ≤ recipSum t T then primeWeight S T else 0) ≤
      exp (-(lam * c)) * rankinProd t lam S := by
  calc ∑ T ∈ S.powerset, (if c ≤ recipSum t T then primeWeight S T else 0)
      ≤ ∑ T ∈ S.powerset, exp (-(lam * c)) *
          ((∏ p ∈ T, rankinFactor t lam p * (1 / p)) * ∏ p ∈ S \ T, (1 - (1 : ℝ) / p)) := by
        refine sum_le_sum fun T _ ↦ ?_
        refine (ite_le_rankin hlam (primeWeight_nonneg hS)).trans (le_of_eq ?_)
        rw [exp_mul_recipSum, primeWeight, prod_mul_distrib]
        ring
    _ = exp (-(lam * c)) * rankinProd t lam S := by
        rw [← mul_sum, ← prod_add, rankinProd]
        congr 1
        refine prod_congr rfl fun p _ ↦ ?_
        ring

/-- $\#\{m \in [1, K] : d \mid m\} \le K/d$. -/
private theorem card_filter_dvd_le (K d : ℕ) :
    (((Icc 1 K).filter (fun m ↦ d ∣ m)).card : ℝ) ≤ K / d := by
  have h : (Icc 1 K).filter (fun m ↦ d ∣ m) = (range K.succ).filter (fun k ↦ k ≠ 0 ∧ d ∣ k) := by
    ext k; simp only [mem_filter, mem_Icc, mem_range]; omega
  rw [h, Nat.card_multiples']
  exact Nat.cast_div_le

/-- For $1 \le m \le K$, the prime factors of $m$ are the primes $p \le K$ dividing $m$. -/
private theorem primeFactors_eq_filter {K m : ℕ} (hm : m ∈ Icc 1 K) :
    m.primeFactors = ((range (K + 1)).filter Nat.Prime).filter (· ∣ m) := by
  rw [mem_Icc] at hm
  ext p
  simp only [Nat.mem_primeFactors, mem_filter, mem_range]
  constructor
  · rintro ⟨hp, hpm, -⟩
    exact ⟨⟨by have := Nat.le_of_dvd (by omega) hpm; omega, hp⟩, hpm⟩
  · rintro ⟨⟨-, hp⟩, hpm⟩
    exact ⟨hp, hpm, by omega⟩

/-- **Anatomy lemma (A2)** (Rankin's trick; compare Hauke-Treuer–Vazquez–Walker, arXiv:2404.15123v2,
Lemma 4.2). For $\lambda \ge 0$,
$\#\{m \in [1, K] : \sum_{p \mid m,\ p \ge t} 1/p \ge c\} \le
e^{-\lambda c} K\, \mathrm{rankinProd}(t, \lambda, \{p \le K \text{ prime}\})$. -/
theorem card_filter_le {t lam : ℝ} (hlam : 0 ≤ lam) (c : ℝ) (K : ℕ) :
    (((Icc 1 K).filter (fun m ↦ c ≤ recipSum t m.primeFactors)).card : ℝ) ≤
      exp (-(lam * c)) * (K * rankinProd t lam ((range (K + 1)).filter Nat.Prime)) := by
  set P := (range (K + 1)).filter Nat.Prime with hP
  set z : ℕ → ℝ := fun p ↦ rankinFactor t lam p - 1 with hz
  have hz0 : ∀ p, 0 ≤ z p := fun p ↦ by
    simp only [hz]; linarith [one_le_rankinFactor (t := t) hlam p]
  rw [card_filter, Nat.cast_sum]
  calc ∑ m ∈ Icc 1 K, (((if c ≤ recipSum t m.primeFactors then 1 else 0 : ℕ)) : ℝ)
      ≤ ∑ m ∈ Icc 1 K, exp (-(lam * c)) * ∑ T ∈ P.powerset,
          (if ∏ p ∈ T, p ∣ m then ∏ p ∈ T, z p else 0) := by
        refine sum_le_sum fun m hm ↦ ?_
        have h1 := ite_le_rankin (c := c) (x := recipSum t m.primeFactors) hlam zero_le_one
        push_cast
        refine h1.trans (le_of_eq ?_)
        rw [mul_one, exp_mul_recipSum, primeFactors_eq_filter hm, prod_filter]
        congr 1
        have : ∀ p ∈ P, (if p ∣ m then rankinFactor t lam p else 1) =
            (if p ∣ m then z p else 0) + 1 := fun p _ ↦ by split_ifs <;> simp [hz]
        rw [prod_congr rfl this, prod_add]
        refine sum_congr rfl fun T hT ↦ ?_
        rw [prod_const_one, mul_one, prod_ite_zero]
        have hTP : ∀ p ∈ T, p.Prime := fun p hp ↦ (mem_filter.1 (mem_powerset.1 hT hp)).2
        congr 1
        exact propext ⟨fun h ↦ prod_primes_dvd m (fun p hp ↦ (hTP p hp).prime) h,
          fun h p hp ↦ (dvd_prod_of_mem _ hp).trans h⟩
    _ = exp (-(lam * c)) * ∑ T ∈ P.powerset,
          (∏ p ∈ T, z p) * (((Icc 1 K).filter (fun m ↦ ∏ p ∈ T, p ∣ m)).card : ℝ) := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun T _ ↦ ?_
        rw [card_filter, Nat.cast_sum, mul_sum]
        refine sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> simp
    _ ≤ exp (-(lam * c)) * ∑ T ∈ P.powerset, (∏ p ∈ T, z p) * (K / ∏ p ∈ T, (p : ℝ)) := by
        gcongr with T hT
        · exact prod_nonneg fun p _ ↦ hz0 p
        · have := card_filter_dvd_le K (∏ p ∈ T, p)
          push_cast at this
          exact this
    _ = exp (-(lam * c)) * (K * rankinProd t lam P) := by
        congr 1
        rw [rankinProd, mul_comm (K : ℝ)]
        have : ∀ p ∈ P, (1 + (rankinFactor t lam p - 1) / p) = z p * (1 / p) + 1 :=
          fun p _ ↦ by simp only [hz]; ring
        rw [prod_congr rfl this, prod_add, sum_mul]
        refine sum_congr rfl fun T _ ↦ ?_
        rw [prod_const_one, mul_one, prod_mul_distrib, prod_div_distrib, prod_const_one]
        ring

/-- For $m \ge 1$, $\sum_{m \le n < m + L} 1/n^2 \le 2/m - 2/(m + L)$. -/
private theorem sum_inv_sq_Ico_le (m : ℕ) (hm : 1 ≤ m) (L : ℕ) :
    ∑ n ∈ Ico m (m + L), (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 / m - 2 / (m + L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega)]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have key : (1 : ℝ) / ((m + L : ℕ) : ℝ) ^ 2 ≤ 2 / (m + L) - 2 / (m + L + 1) := by
      push_cast
      have hpos : (0 : ℝ) < m + L := by positivity
      rw [div_sub_div _ _ hpos.ne' (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast at key ⊢
    have e : (m : ℝ) + ((L : ℝ) + 1) = m + L + 1 := by ring
    rw [e]
    linarith

/-- For $t \ge 1$ and a finite set $S$ of natural numbers,
$\sum_{p \in S,\ p \ge t} 1/p^2 \le 2/t$. -/
theorem sum_inv_sq_le {t : ℝ} (ht : 1 ≤ t) (S : Finset ℕ) :
    ∑ p ∈ S.filter (fun p : ℕ ↦ t ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / t := by
  set m := ⌈t⌉₊ with hm
  have htm : t ≤ m := Nat.le_ceil t
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  set L := S.sup id + 1
  have hsub : S.filter (fun p : ℕ ↦ t ≤ (p : ℝ)) ⊆ Ico m (m + L) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_Ico]
    refine ⟨Nat.ceil_le.2 hp.2, ?_⟩
    have : p ≤ S.sup id := le_sup (f := id) hp.1
    omega
  calc ∑ p ∈ S.filter (fun p : ℕ ↦ t ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ n ∈ Ico m (m + L), (1 : ℝ) / (n : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ 2 / m - 2 / (m + L) := sum_inv_sq_Ico_le m hm1 L
    _ ≤ 2 / t := by
        have : 0 ≤ 2 / ((m : ℝ) + L) := by positivity
        have : 2 / (m : ℝ) ≤ 2 / t := div_le_div_of_nonneg_left (by norm_num) (by linarith) htm
        linarith

/-- $e^u - 1 \le u e^u$ for every real $u$. -/
private theorem exp_sub_one_le (u : ℝ) : exp u - 1 ≤ u * exp u := by
  have h := add_one_le_exp (-u)
  have h2 : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  nlinarith [exp_pos u]

/-- **Anatomy lemma (A3).** For $t \ge 1$ and every finite set $S$ of natural numbers,
$\mathrm{rankinProd}(t, 12t, S) \le \exp(24 e^{12})$. -/
theorem rankinProd_le {t : ℝ} (ht : 1 ≤ t) (S : Finset ℕ) :
    rankinProd t (12 * t) S ≤ exp (24 * exp 12) := by
  have hx0 : ∀ p ∈ S, 0 ≤ (rankinFactor t (12 * t) p - 1) / p := fun p _ ↦
    div_nonneg (by linarith [one_le_rankinFactor (t := t) (by linarith : (0 : ℝ) ≤ 12 * t) p])
      (Nat.cast_nonneg p)
  calc rankinProd t (12 * t) S
      ≤ ∏ p ∈ S, exp ((rankinFactor t (12 * t) p - 1) / p) :=
        prod_le_prod₀ (fun p hp ↦ by linarith [hx0 p hp]) fun p _ ↦ by
          linarith [add_one_le_exp ((rankinFactor t (12 * t) p - 1) / p)]
    _ = exp (∑ p ∈ S, (rankinFactor t (12 * t) p - 1) / p) := (exp_sum _ _).symm
    _ ≤ exp (24 * exp 12) := by
        rw [exp_le_exp]
        calc ∑ p ∈ S, (rankinFactor t (12 * t) p - 1) / p
            = ∑ p ∈ S.filter (fun p : ℕ ↦ t ≤ (p : ℝ)), (exp (12 * t / p) - 1) / p := by
              rw [sum_filter]
              refine sum_congr rfl fun p _ ↦ ?_
              unfold rankinFactor
              split_ifs <;> simp
          _ ≤ ∑ p ∈ S.filter (fun p : ℕ ↦ t ≤ (p : ℝ)), 12 * t * exp 12 * (1 / (p : ℝ) ^ 2) := by
              refine sum_le_sum fun p hp ↦ ?_
              rw [mem_filter] at hp
              have hp0 : (0 : ℝ) < p := by linarith [hp.2]
              have h1 := exp_sub_one_le (12 * t / p)
              have h2 : exp (12 * t / p) ≤ exp 12 := by
                rw [exp_le_exp, div_le_iff₀ hp0]; nlinarith [hp.2]
              have h3 : exp (12 * t / p) - 1 ≤ 12 * t / p * exp 12 :=
                h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
              calc (exp (12 * t / p) - 1) / p ≤ 12 * t / p * exp 12 / p :=
                    div_le_div_of_nonneg_right h3 hp0.le
                _ = 12 * t * exp 12 * (1 / (p : ℝ) ^ 2) := by field_simp
          _ = 12 * t * exp 12 * ∑ p ∈ S.filter (fun p : ℕ ↦ t ≤ (p : ℝ)), 1 / (p : ℝ) ^ 2 := by
              rw [mul_sum]
          _ ≤ 12 * t * exp 12 * (2 / t) :=
              mul_le_mul_of_nonneg_left (sum_inv_sq_le ht S) (by positivity)
          _ = 24 * exp 12 := by field_simp; ring

end MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment
