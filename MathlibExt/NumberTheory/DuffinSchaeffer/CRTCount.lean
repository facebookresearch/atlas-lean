/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Periodic

/-!
# Counting residues with conditions modulo the primes dividing `g`

If, for each prime $p \mid g$, a condition $Q_p(s)$ on natural numbers depends only on
$s \bmod p$, then by the Chinese remainder theorem the number of $s \in [0, g)$ satisfying every
$Q_p$ is $(g / \operatorname{rad} g) \prod_{p \mid g} \#\{0 \le x < p : Q_p(x)\}$.

## Main results

* `card_filter_range_forall_primeFactors`: the exact count.
* `card_filter_range_forall_primeFactors_le`: the upper bound
  $g \prod_{p \mid g} (1 - \nu(p)/p)$ when at least $\nu(p)$ residues fail $Q_p$.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open Finset

/-- A predicate of period `m` holds for `k` times as many `n < k * m` as `n < m`. -/
private lemma count_mul_of_periodic {P : ℕ → Prop} [DecidablePred P] {m : ℕ}
    (hP : Function.Periodic P m) (k : ℕ) : Nat.count P (k * m) = k * Nat.count P m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : Nat.count (fun j ↦ P (k * m + j)) m = Nat.count P m := by
      simp only [Nat.count_eq_card_filter_range]
      congr 1
      exact filter_congr fun j _ ↦ by rw [add_comm]; simpa using iff_of_eq (hP.nat_mul k j)
    rw [add_mul, one_mul, Nat.count_add, ih, h, add_mul, one_mul]

/-- Chinese remainder theorem for counting: for coprime `a, b`, the residues `s < a * b` with
`A (s % a)` and `B (s % b)` are counted by the product of the two counts. -/
private lemma card_filter_range_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) (ha : a ≠ 0)
    (hb : b ≠ 0) (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B] :
    #{s ∈ range (a * b) | A (s % a) ∧ B (s % b)} = #{x ∈ range a | A x} * #{y ∈ range b | B y} := by
  rw [← card_product]
  refine card_nbij (fun s ↦ (s % a, s % b)) ?_ ?_ ?_
  · intro s hs
    simp only [mem_coe, mem_filter, mem_range, mem_product] at hs ⊢
    exact ⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero ha), hs.2.1⟩,
      Nat.mod_lt _ (Nat.pos_of_ne_zero hb), hs.2.2⟩
  · intro s hs t ht hst
    simp only [mem_coe, mem_filter, mem_range, Prod.mk.injEq] at hs ht hst
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hab).1 ⟨hst.1, hst.2⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt ht.1] at h
  · rintro ⟨x, y⟩ hxy
    simp only [mem_coe, mem_filter, mem_range, mem_product] at hxy
    set c := Nat.chineseRemainder hab x y
    have hca : (c : ℕ) % a = x := by rw [c.2.1, Nat.mod_eq_of_lt hxy.1.1]
    have hcb : (c : ℕ) % b = y := by rw [c.2.2, Nat.mod_eq_of_lt hxy.2.1]
    refine ⟨c, ?_, by simp [hca, hcb]⟩
    simp only [mem_coe, mem_filter, mem_range, hca, hcb]
    exact ⟨Nat.chineseRemainder_lt_mul hab x y ha hb, hxy.1.2, hxy.2.2⟩

/-- The count of `card_filter_range_forall_primeFactors` modulo the product of a finite set of
primes. -/
private lemma card_filter_range_prod (Q : ℕ → ℕ → Prop) [∀ p, DecidablePred (Q p)]
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (hQ : ∀ p ∈ T, ∀ s, Q p s ↔ Q p (s % p)) :
    #{s ∈ range (∏ p ∈ T, p) | ∀ p ∈ T, Q p s} = ∏ p ∈ T, #{x ∈ range p | Q p x} := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    have hp := hT p (mem_insert_self p T)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq ↦ hT q (mem_insert_of_mem hq)
    have hm : ∏ q ∈ T, q ≠ 0 := prod_ne_zero_iff.2 fun q hq ↦ (hT' q hq).ne_zero
    have hcop : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hT' q hq)).2 fun h ↦ hpT (h ▸ hq)
    rw [prod_insert hpT, prod_insert hpT, ← ih hT' fun q hq ↦ hQ q (mem_insert_of_mem hq),
      ← card_filter_range_mul_of_coprime hcop hp.ne_zero hm]
    congr 1
    refine filter_congr fun s _ ↦ ?_
    rw [forall_mem_insert, hQ p (mem_insert_self p T)]
    refine and_congr_right fun _ ↦ forall₂_congr fun q hq ↦ ?_
    rw [hQ q (mem_insert_of_mem hq), hQ q (mem_insert_of_mem hq) (s % ∏ q ∈ T, q),
      Nat.mod_mod_of_dvd s (dvd_prod_of_mem _ hq)]

/-- **Chinese remainder count.** Let $g$ be a natural number and, for each prime $p \mid g$, let
$Q_p$ be a condition on natural numbers with $Q_p(s) \iff Q_p(s \bmod p)$. Then the number of
$s \in [0, g)$ satisfying $Q_p(s)$ for every prime $p \mid g$ equals
$(g / \prod_{p \mid g} p) \cdot \prod_{p \mid g} \#\{0 \le x < p : Q_p(x)\}$. -/
theorem card_filter_range_forall_primeFactors (g : ℕ) (Q : ℕ → ℕ → Prop)
    [∀ p, DecidablePred (Q p)] (hQ : ∀ p ∈ g.primeFactors, ∀ s, Q p s ↔ Q p (s % p)) :
    ((Finset.range g).filter (fun s ↦ ∀ p ∈ g.primeFactors, Q p s)).card =
      (g / ∏ p ∈ g.primeFactors, p) *
        ∏ p ∈ g.primeFactors, ((Finset.range p).filter (Q p)).card := by
  have hper : Function.Periodic (fun s ↦ ∀ p ∈ g.primeFactors, Q p s)
      (∏ p ∈ g.primeFactors, p) := fun s ↦ propext <| forall₂_congr fun p hp ↦ by
    rw [hQ p hp, hQ p hp s, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (dvd_prod_of_mem _ hp), add_zero, Nat.mod_mod]
  have h := count_mul_of_periodic hper (g / ∏ p ∈ g.primeFactors, p)
  rw [Nat.div_mul_cancel (Nat.prod_primeFactors_dvd g), Nat.count_eq_card_filter_range,
    Nat.count_eq_card_filter_range,
    card_filter_range_prod Q _ (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hQ] at h
  exact h

/-- **Chinese remainder count, density form.** Under the hypotheses of
`card_filter_range_forall_primeFactors`, if for every prime $p \mid g$ at least $\nu(p)$ residues
$0 \le x < p$ fail $Q_p$, i.e. $\#\{0 \le x < p : Q_p(x)\} + \nu(p) \le p$, then the number of
$s \in [0, g)$ satisfying every $Q_p$ is at most $g \prod_{p \mid g} (1 - \nu(p)/p)$. -/
theorem card_filter_range_forall_primeFactors_le (g : ℕ) (Q : ℕ → ℕ → Prop)
    [∀ p, DecidablePred (Q p)] (hQ : ∀ p ∈ g.primeFactors, ∀ s, Q p s ↔ Q p (s % p))
    (ν : ℕ → ℕ) (hν : ∀ p ∈ g.primeFactors, ((Finset.range p).filter (Q p)).card + ν p ≤ p) :
    (((Finset.range g).filter (fun s ↦ ∀ p ∈ g.primeFactors, Q p s)).card : ℝ) ≤
      g * ∏ p ∈ g.primeFactors, (1 - (ν p : ℝ) / p) := by
  have hg' : (g : ℝ) = ((g / ∏ p ∈ g.primeFactors, p : ℕ) : ℝ) *
      ∏ p ∈ g.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.cast_mul, Nat.div_mul_cancel (Nat.prod_primeFactors_dvd g)]
  rw [card_filter_range_forall_primeFactors g Q hQ, Nat.cast_mul, Nat.cast_prod, hg',
    mul_assoc, ← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun p hp ↦ ?_)
    (Nat.cast_nonneg _)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hp0, le_sub_iff_add_le]
  exact_mod_cast hν p hp

end MathlibExt.NumberTheory.DuffinSchaeffer
