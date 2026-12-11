/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.Basic

/-!
# Ramified bound for prime divisors of `x ^ n - 1`

For `n = ∏_{i=1}^m p_i^{a_i}` with strictly increasing primes `p_i`, `x > 1`, and a prime
factor `p_α` of `n` lying in the prime class `Π^τ` at position `b`, the number `ω_n` of distinct
prime factors of `x ^ n - 1` admits a composition across the classes `Π^j` meeting ramified
bounds. If `p_α ∣ x ^ n - 1` and `k_τ ≤ b`, block `τ` has its largest factor replaced by
`p_α` (otherwise block `τ` is unchanged), and block `α` gains the factor `p_α ^ a_α`; if
`p_α ∤ x ^ n - 1` and `b < k_τ`, block `τ` drops `p_α` and takes the next element.

## Main results

* `ramified_bound_prime_divisors`: the ramified bound stated as the existence of a composition
  meeting every bound.

## References

* Gustav Kjærbye Bagger, *Hybrid Bounds for Prime Divisors*, INTEGERS 26 (2026),
  Article A95, Theorem 2 (`integers-2026-A95-thm-2`).
-/

namespace MetaMathlibExt

open Finset

private theorem mem_of_nth_eq {P : ℕ → Prop} {b v : ℕ}
    (h : Nat.nth P b = v) (hv : v ≠ 0) : P v := by
  have hmem : Nat.nth P b ∈ insert (0 : ℕ) (Set.ofPred P) :=
    Nat.range_nth_subset ⟨b, rfl⟩
  have hmem2 := Set.mem_insert_iff.mp hmem
  rcases hmem2 with h0 | hP
  · rw [h] at h0
    exact absurd h0 hv
  · rw [h] at hP
    exact hP

private theorem last_index_eq_of_mem_class (m : ℕ) (p : ℕ → ℕ) {τ α : ℕ}
    (hτm : τ ≤ m)
    (hcong : τ = 0 ∨ Nat.ModEq (p τ) (p α) 1)
    (hfresh : ∀ s ∈ Finset.Ioc τ m, ¬ Nat.ModEq (p s) (p α) 1) :
    ((Icc 1 m).filter (fun s => Nat.ModEq (p s) (p α) 1)).sup id = τ := by
  classical
  by_cases hτ0 : τ = 0
  · subst hτ0
    have hempty : (Finset.Icc 1 m).filter (fun s => Nat.ModEq (p s) (p α) 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
      exact hfresh s (Finset.mem_Ioc.mpr ⟨(Finset.mem_Icc.mp hs1).1,
        (Finset.mem_Icc.mp hs1).2⟩) hs2
    simp [hempty]
  · have hτ1 : 1 ≤ τ := Nat.one_le_iff_ne_zero.mpr hτ0
    have hτmem : τ ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hτ1, hτm⟩
    have hcon : Nat.ModEq (p τ) (p α) 1 := hcong.resolve_left hτ0
    have hmem : τ ∈ (Finset.Icc 1 m).filter (fun s => Nat.ModEq (p s) (p α) 1) :=
      Finset.mem_filter.mpr ⟨hτmem, hcon⟩
    apply le_antisymm
    · apply Finset.sup_le
      intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
      simp only [id_eq]
      by_contra hlt
      exact hfresh s (Finset.mem_Ioc.mpr ⟨not_le.mp hlt,
        (Finset.mem_Icc.mp hs1).2⟩) hs2
    · exact Finset.le_sup (f := id) hmem

private theorem tau_ne_of_mem_class {m : ℕ} {p : ℕ → ℕ} {τ α : ℕ}
    (hα : α ∈ Finset.Icc 1 m)
    (hprime : (p α).Prime)
    (hcong : τ = 0 ∨ Nat.ModEq (p τ) (p α) 1) : τ ≠ α := by
  rintro rfl
  rcases hcong with rfl | hmod
  · simp only [Finset.mem_Icc] at hα
    omega
  · have hle1 : 1 ≤ p τ := hprime.one_le
    have hdvd : p τ ∣ p τ - 1 := (Nat.modEq_iff_dvd' hle1).mp hmod.symm
    have hpos : 0 < p τ - 1 := Nat.sub_pos_of_lt hprime.one_lt
    have hle := Nat.le_of_dvd hpos hdvd
    omega

private theorem tau_lt_of_mem_class {m : ℕ} {p : ℕ → ℕ} {τ α : ℕ}
    (hτm : τ ≤ m) (hα : α ∈ Finset.Icc 1 m)
    (hprime : (p α).Prime)
    (hmono : StrictMonoOn p (Finset.Icc 1 m))
    (hcong : τ = 0 ∨ Nat.ModEq (p τ) (p α) 1)
    (hne : τ ≠ α) : τ < α := by
  by_cases hτ0 : τ = 0
  · subst hτ0
    exact (Finset.mem_Icc.mp hα).1
  · rcases lt_or_ge τ α with h | hle
    · exact h
    have hαlt : α < τ := lt_of_le_of_ne hle (Ne.symm hne)
    have hτmem : τ ∈ Finset.Icc 1 m :=
      Finset.mem_Icc.mpr ⟨le_trans (Finset.mem_Icc.mp hα).1 hαlt.le, hτm⟩
    have hplt : p α < p τ := hmono hα hτmem hαlt
    have hcon : Nat.ModEq (p τ) (p α) 1 := hcong.resolve_left hτ0
    have hdvd : p τ ∣ p α - 1 :=
      (Nat.modEq_iff_dvd' hprime.one_le).mp hcon.symm
    have hpos : 0 < p α - 1 := Nat.sub_pos_of_lt hprime.one_lt
    have hle2 := Nat.le_of_dvd hpos hdvd
    have h1 := hprime.one_le
    omega

private theorem prime_pow_succ_dvd_prefix_sub_one (m : ℕ) (p a : ℕ → ℕ)
    (hp : ∀ i ∈ Finset.Icc 1 m, (p i).Prime)
    {x : ℕ} (hx : 1 < x) {α : ℕ}
    (hα : α ∈ Finset.Icc 1 m) {τ : ℕ} (hτα : τ < α)
    (hfresh : ∀ s ∈ Finset.Ioc τ m, ¬ Nat.ModEq (p s) (p α) 1)
    (hdiv : p α ∣ x ^ (∏ i ∈ Finset.Icc 1 m, p i ^ a i) - 1)
    {t : ℕ} (hαt : α ≤ t) (htm : t ≤ m) :
    p α ^ (a α + 1) ∣ x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) - 1 := by
  classical
  have hpα : (p α).Prime := hp α hα
  have hfact : Fact (p α).Prime := ⟨hpα⟩
  have hn : (∏ i ∈ Finset.Icc 1 m, p i ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hp i hi).ne_zero
  have hpow : 1 < x ^ (∏ i ∈ Finset.Icc 1 m, p i ^ a i) := one_lt_pow₀ hx hn
  have hz : (x : ZMod (p α)) ^ (∏ i ∈ Finset.Icc 1 m, p i ^ a i) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ (p α)).mpr
        ((Nat.modEq_iff_dvd' hpow.le).mpr hdiv).symm
  have hxz : (x : ZMod (p α)) ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow hn] at hz
    exact zero_ne_one hz
  have hdvd_n : orderOf (x : ZMod (p α)) ∣ ∏ i ∈ Finset.Icc 1 m, p i ^ a i :=
    orderOf_dvd_of_pow_eq_one hz
  have hord : orderOf (x : ZMod (p α)) ∣ p α - 1 :=
    ZMod.orderOf_dvd_card_sub_one hxz
  have hdvd_prefix : ∀ (m t d : ℕ) (p a : ℕ → ℕ),
      (∀ i ∈ Icc 1 m, (p i).Prime) → t ≤ m →
      d ∣ ∏ i ∈ Icc 1 m, p i ^ a i →
      (∀ s ∈ Ioc t m, ¬ p s ∣ d) → d ∣ ∏ i ∈ Icc 1 t, p i ^ a i := by
    intro m t d p a hp ht hd hc
    induction m with
    | zero =>
      have htz : t = 0 := Nat.eq_zero_of_le_zero ht
      simpa only [htz] using hd
    | succ m ih =>
      by_cases htm : t ≤ m
      · have hlast : m + 1 ∈ Icc 1 (m + 1) := mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩
        have hcop := (hp _ hlast).coprime_pow_of_not_dvd (m := a (m + 1))
          (hc _ (mem_Ioc.mpr ⟨by omega, le_rfl⟩))
        rw [prod_Icc_succ_top (Nat.succ_pos m)] at hd
        exact ih (fun i hi => hp i (Icc_subset_Icc_right (Nat.le_succ m) hi)) htm
          (hcop.dvd_of_dvd_mul_right hd)
          (fun s hs => hc s (mem_Ioc.mpr ⟨(mem_Ioc.mp hs).1,
            (mem_Ioc.mp hs).2.trans (Nat.le_succ m)⟩))
      · have hteq : t = m + 1 := by omega
        simpa only [hteq] using hd
  have hdt : orderOf (x : ZMod (p α)) ∣ ∏ i ∈ Finset.Icc 1 t, p i ^ a i :=
    hdvd_prefix m t _ p a hp htm hdvd_n (fun s hs hsd =>
      hfresh s (Finset.mem_Ioc.mpr ⟨(hτα.trans_le hαt).trans (Finset.mem_Ioc.mp hs).1,
        (Finset.mem_Ioc.mp hs).2⟩)
        (((Nat.modEq_iff_dvd' hpα.one_le).mpr (hsd.trans hord)).symm))
  have hαtmem : α ∈ Finset.Icc 1 t :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hα).1, hαt⟩
  have hpadvd : p α ^ a α ∣ ∏ s ∈ Finset.Icc 1 t, p s ^ a s :=
    Finset.dvd_prod_of_mem (fun s => p s ^ a s) hαtmem
  set M := (∏ s ∈ Finset.Icc 1 t, p s ^ a s) / p α ^ a α with hMdef
  have hNt : M * p α ^ a α = ∏ s ∈ Finset.Icc 1 t, p s ^ a s :=
    Nat.div_mul_cancel hpadvd
  have hcop : Nat.Coprime (orderOf (x : ZMod (p α))) (p α ^ a α) :=
    Nat.coprime_of_dvd fun q hq hqd hqp => by
      have hqpα : q ∣ p α := hq.prime.dvd_of_dvd_pow hqp
      have heq : q = p α := (Nat.prime_dvd_prime_iff_eq hq hpα).mp hqpα
      subst heq
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hpα.one_lt) (hqd.trans hord)
      have h1 := hpα.one_le
      omega
  have hdM : orderOf (x : ZMod (p α)) ∣ M := by
    apply hcop.dvd_of_dvd_mul_right
    rw [hNt]
    exact hdt
  have hxdvd : ∀ e : ℕ, orderOf (x : ZMod (p α)) ∣ e → p α ∣ x ^ e - 1 := by
    intro e he
    have h1e : (x : ZMod (p α)) ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp he
    have h1le : (1 : ℕ) ≤ x ^ e := one_le_pow₀ (le_of_lt hx)
    exact (Nat.modEq_iff_dvd' h1le).mp
      (((ZMod.natCast_eq_natCast_iff _ _ (p α)).mp
        (by simpa only [Nat.cast_pow, Nat.cast_one] using h1e)).symm)
  have hMnat : p α ∣ x ^ M - 1 := hxdvd M hdM
  have hMcast : ((x ^ M - 1 : ℕ) : ℤ) = (x : ℤ) ^ M - 1 := by
    rw [Nat.cast_sub (one_le_pow₀ (le_of_lt hx))]
    simp
  have hMz : (p α : ℤ) ∣ (x : ℤ) ^ M - 1 := by
    rw [← hMcast]
    exact Int.natCast_dvd_natCast.mpr hMnat
  have hfin : (p α : ℤ) ^ (a α + 1) ∣
      (x : ℤ) ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) - 1 := by
    have h := dvd_sub_pow_of_dvd_sub hMz (a α)
    rw [← pow_mul, one_pow, hNt] at h
    exact h
  have hcastN : ((x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) - 1 : ℕ) : ℤ) =
      (x : ℤ) ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) - 1 := by
    rw [Nat.cast_sub (one_le_pow₀ (le_of_lt hx))]
    simp
  have hfin2 : ((p α ^ (a α + 1) : ℕ) : ℤ) ∣
      ((x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_pow, hcastN]
    exact hfin
  exact Int.natCast_dvd_natCast.mp hfin2

private theorem block_le_of_mem_le {P : ℕ → Prop} {s : Finset ℕ} {q : ℕ}
    (hs : ∀ ρ ∈ s, P ρ) (hmem : q ∈ s) :
    q * ∏ i ∈ Finset.range (s.card - 1), Nat.nth P i ≤ ∏ ρ ∈ s, ρ := by
  classical
  have hprod_nth : ∀ (P : ℕ → Prop) (s : Finset ℕ),
      (∀ q ∈ s, P q) → ∏ i ∈ range s.card, Nat.nth P i ≤ ∏ q ∈ s, q := by
    intro P s hs
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert q s hlt ih =>
      have hq := hs q (mem_insert_self q s)
      have hs' : ∀ r ∈ s, P r := forall_of_forall_insert hs
      have hcount : s.card ≤ Nat.count P q := by
        rw [Nat.count_eq_card_filter_range]
        exact card_le_card fun r hr => mem_filter.mpr ⟨mem_range.mpr (hlt r hr), hs' r hr⟩
      have hnth := Nat.nth_le_nth' hcount (fun hf => Nat.count_lt_card hf hq)
      rw [Nat.nth_count hq] at hnth
      have hqs : q ∉ s := fun h => (hlt q h).false
      rw [card_insert_of_notMem hqs, prod_range_succ, prod_insert hqs, mul_comm q]
      exact Nat.mul_le_mul (ih hs') hnth
  have hcard : (s.erase q).card = s.card - 1 := Finset.card_erase_of_mem hmem
  have hle : ∏ i ∈ Finset.range (s.card - 1), Nat.nth P i ≤ ∏ ρ ∈ s.erase q, ρ := by
    rw [← hcard]
    exact hprod_nth P (s.erase q) (fun ρ hρ => hs ρ (Finset.mem_erase.mp hρ).2)
  have hsplit : ∏ ρ ∈ s, ρ = q * ∏ ρ ∈ s.erase q, ρ :=
    (Finset.mul_prod_erase s (fun ρ => ρ) hmem).symm
  rw [hsplit]
  exact Nat.mul_le_mul_left _ hle

private theorem block_le_of_not_mem {P : ℕ → Prop} {s : Finset ℕ} {q b : ℕ}
    (hs : ∀ ρ ∈ s, P ρ) (hnmem : q ∉ s) (hq : P q)
    (hlt : b < s.card) (hr : Nat.nth P b = q) (hqpos : 0 < q) :
    ∏ i ∈ (Finset.range (s.card + 1)).erase b, Nat.nth P i ≤ ∏ ρ ∈ s, ρ := by
  classical
  have hprod_nth : ∀ (P : ℕ → Prop) (s : Finset ℕ),
      (∀ q ∈ s, P q) → ∏ i ∈ range s.card, Nat.nth P i ≤ ∏ q ∈ s, q := by
    intro P s hs
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert q s hlt ih =>
      have hq := hs q (mem_insert_self q s)
      have hs' : ∀ r ∈ s, P r := forall_of_forall_insert hs
      have hcount : s.card ≤ Nat.count P q := by
        rw [Nat.count_eq_card_filter_range]
        exact card_le_card fun r hr => mem_filter.mpr ⟨mem_range.mpr (hlt r hr), hs' r hr⟩
      have hnth := Nat.nth_le_nth' hcount (fun hf => Nat.count_lt_card hf hq)
      rw [Nat.nth_count hq] at hnth
      have hqs : q ∉ s := fun h => (hlt q h).false
      rw [card_insert_of_notMem hqs, prod_range_succ, prod_insert hqs, mul_comm q]
      exact Nat.mul_le_mul (ih hs') hnth
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hnmem
  have hle : ∏ i ∈ Finset.range (s.card + 1), Nat.nth P i ≤ ∏ ρ ∈ insert q s, ρ := by
    rw [← hcard]
    exact hprod_nth P (insert q s) (by
      intro ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | hmem
      · exact hq
      · exact hs ρ hmem)
  rw [Finset.prod_insert hnmem] at hle
  have hbmem : b ∈ Finset.range (s.card + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hlt.le)
  have hsplit : ∏ i ∈ Finset.range (s.card + 1), Nat.nth P i =
      q * ∏ i ∈ (Finset.range (s.card + 1)).erase b, Nat.nth P i := by
    have h := Finset.mul_prod_erase (Finset.range (s.card + 1))
      (fun i => Nat.nth P i) hbmem
    simpa only [hr] using h.symm
  rw [hsplit] at hle
  exact Nat.le_of_mul_le_mul_left hle hqpos

/-- The ramified bound. Let `n = ∏_{i=1}^m p_i^{a_i}` with primes `p_1 < ⋯ < p_m` (the ordering
the source fixes at the start of its Section 5), `x > 1`, `ω_n = ω(x^n - 1)`, and, with
`p_0 := 1`, let `r_{i,j}` be the `i`-th element (`Nat.nth`, `0`-indexed here) of
`Π^j = {ρ prime : ρ ≡ 1 (mod p_j), ρ ≢ 1 (mod p_s) for j < s ≤ m}`. Fix a prime factor `p_α` of
`n` and write `p_α = r_{b,τ}` with `τ ≤ m`. As in `hybrid_bound_prime_divisors`, the source's
`x ≥ min_{k_0 + ⋯ + k_m = ω_n} max_t (1 + ∏_{j ≤ t} δ_α(j) ∏_{i ≤ k_j} r_{i,j})^{T(t)}` is stated
as the existence of a composition `k` (parts in `ℕ`, not `ℤ⁺`) meeting every bound after raising
to the power `∏_{s ≤ t} p_s^{a_s}`. The factors `δ_α(j)` are applied to the block products: if
`p_α ∣ x^n - 1`, block `τ` with `k_τ < b` (`1`-indexed in the source, `k_τ ≤ b` here) has its
largest factor `r_{k_τ,τ}` replaced by `p_α`, and block `α` gains the factor `p_α^{a_α}`; if
`p_α ∤ x^n - 1`, block `τ` with `k_τ ≥ b` drops `p_α` and takes the next element instead. In
the divisible case the composition also has `k_τ > 0` (the source's `δ_α(τ)` is undefined at
`k_τ = 0`). The source's worked example (`n = 3`, `ω_3 = 10`: `x ≥ 4387` if `3 ∣ x^3 - 1`,
`x ≥ 5423` otherwise) is reproduced exactly by this reading. Definitions follow the arXiv version
(arXiv:2412.00010), whose statement matches the journal record. The source's factors are
all primes, and since `Nat.nth` returns `0` past the end of a finite set, the statement
requires every factor to be a genuine (positive) element of its prime class.

Source: Gustav Kjærbye Bagger, *Hybrid Bounds for Prime Divisors*, INTEGERS 26 (2026),
Article A95, Theorem 2 (`integers-2026-A95-thm-2`). -/
public theorem ramified_bound_prime_divisors (m : ℕ) (p a : ℕ → ℕ)
    (hp : ∀ i ∈ Finset.Icc 1 m, (p i).Prime) (hmono : StrictMonoOn p (Finset.Icc 1 m))
    (ha : ∀ i ∈ Finset.Icc 1 m, 0 < a i) {x : ℕ} (hx : 1 < x) {α : ℕ}
    (hα : α ∈ Finset.Icc 1 m) :
    let n := ∏ i ∈ Finset.Icc 1 m, p i ^ a i
    let r : ℕ → ℕ → ℕ := fun j i => Nat.nth (fun ρ => ρ.Prime ∧
      (j = 0 ∨ Nat.ModEq (p j) ρ 1) ∧ ∀ s ∈ Finset.Ioc j m, ¬ Nat.ModEq (p s) ρ 1) i
    let R : ℕ → ℕ → ℕ := fun j k => ∏ i ∈ Finset.range k, r j i
    ∀ τ ≤ m, ∀ b, r τ b = p α →
      ∃ k : ℕ → ℕ, ∑ j ∈ Finset.range (m + 1), k j = (x ^ n - 1).primeFactors.card ∧
        (∀ j ≤ m, ∀ i < k j, 0 < r j i) ∧
        if p α ∣ x ^ n - 1 then
          0 < k τ ∧ ∀ t ≤ m,
            1 + ∏ j ∈ Finset.range (t + 1),
                (if j = τ then (if k τ ≤ b then p α * R τ (k τ - 1) else R τ (k τ))
                  else if j = α then p α ^ a α * R α (k α) else R j (k j)) ≤
              x ^ ∏ s ∈ Finset.Icc 1 t, p s ^ a s
        else
          0 < r τ (k τ) ∧ ∀ t ≤ m,
            1 + ∏ j ∈ Finset.range (t + 1),
                (if j = τ ∧ b < k τ then ∏ i ∈ (Finset.range (k τ + 1)).erase b, r τ i
                  else R j (k j)) ≤
              x ^ ∏ s ∈ Finset.Icc 1 t, p s ^ a s
    := by
  classical
  -- `ha` is unused (see the docstring note on `0 < a_i`); keep it to silence the linter.
  have _ := ha
  intro n r R τ hτm b hr
  have hn : n = ∏ i ∈ Finset.Icc 1 m, p i ^ a i := rfl
  have hrw : ∀ j i, r j i = Nat.nth (fun ρ => ρ.Prime ∧
      (j = 0 ∨ Nat.ModEq (p j) ρ 1) ∧
        ∀ s ∈ Finset.Ioc j m, ¬ Nat.ModEq (p s) ρ 1) i := fun j i => rfl
  have hR : ∀ j k, R j k = ∏ i ∈ Finset.range k, Nat.nth (fun ρ => ρ.Prime ∧
      (j = 0 ∨ Nat.ModEq (p j) ρ 1) ∧
        ∀ s ∈ Finset.Ioc j m, ¬ Nat.ModEq (p s) ρ 1) i := fun j k => rfl
  rw [hrw] at hr
  have hpα : (p α).Prime := hp α hα
  have hPα : (p α).Prime ∧ (τ = 0 ∨ Nat.ModEq (p τ) (p α) 1) ∧
      ∀ s ∈ Finset.Ioc τ m, ¬ Nat.ModEq (p s) (p α) 1 :=
    mem_of_nth_eq hr hpα.ne_zero
  have hcong : τ = 0 ∨ Nat.ModEq (p τ) (p α) 1 := hPα.2.1
  have hfresh : ∀ s ∈ Finset.Ioc τ m, ¬ Nat.ModEq (p s) (p α) 1 := hPα.2.2
  have hlastα : ((Icc 1 m).filter (fun s => Nat.ModEq (p s) (p α) 1)).sup id = τ :=
    last_index_eq_of_mem_class m p hτm hcong hfresh
  have hne : τ ≠ α := tau_ne_of_mem_class hα hpα hcong
  have hτα : τ < α := tau_lt_of_mem_class hτm hα hpα hmono hcong hne
  have hn0 : n ≠ 0 := by
    rw [hn]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hp i hi).ne_zero
  have hpow1 : 1 < x ^ n := one_lt_pow₀ hx hn0
  let S := (x ^ n - 1).primeFactors
  let f := fun ρ => ((Icc 1 m).filter (fun s => Nat.ModEq (p s) ρ 1)).sup id
  let B := fun j => S.filter (fun ρ => f ρ = j)
  let P := fun j ρ => ρ.Prime ∧ (j = 0 ∨ Nat.ModEq (p j) ρ 1) ∧
    ∀ s ∈ Finset.Ioc j m, ¬ Nat.ModEq (p s) ρ 1
  have hprod_nth : ∀ (P : ℕ → Prop) (s : Finset ℕ),
      (∀ q ∈ s, P q) → ∏ i ∈ range s.card, Nat.nth P i ≤ ∏ q ∈ s, q := by
    intro P s hs
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert q s hlt ih =>
      have hq := hs q (mem_insert_self q s)
      have hs' : ∀ r ∈ s, P r := forall_of_forall_insert hs
      have hcount : s.card ≤ Nat.count P q := by
        rw [Nat.count_eq_card_filter_range]
        exact card_le_card fun r hr => mem_filter.mpr ⟨mem_range.mpr (hlt r hr), hs' r hr⟩
      have hnth := Nat.nth_le_nth' hcount (fun hf => Nat.count_lt_card hf hq)
      rw [Nat.nth_count hq] at hnth
      have hqs : q ∉ s := fun h => (hlt q h).false
      rw [card_insert_of_notMem hqs, prod_range_succ, prod_insert hqs, mul_comm q]
      exact Nat.mul_le_mul (ih hs') hnth
  have hnth_mem : ∀ (P : ℕ → Prop) (s : Finset ℕ),
      (∀ q ∈ s, P q) → ∀ {i : ℕ}, i < s.card → P (Nat.nth P i) := by
    intro P s hs i hi
    apply Nat.nth_mem
    intro hf
    exact hi.trans_le (card_le_card fun q hq => hf.mem_toFinset.mpr (hs q hq))
  have hdvd_prefix : ∀ (m t d : ℕ) (p a : ℕ → ℕ),
      (∀ i ∈ Icc 1 m, (p i).Prime) → t ≤ m →
      d ∣ ∏ i ∈ Icc 1 m, p i ^ a i →
      (∀ s ∈ Ioc t m, ¬ p s ∣ d) → d ∣ ∏ i ∈ Icc 1 t, p i ^ a i := by
    intro m t d p a hp ht hd hc
    induction m with
    | zero =>
      have htz : t = 0 := Nat.eq_zero_of_le_zero ht
      simpa only [htz] using hd
    | succ m ih =>
      by_cases htm : t ≤ m
      · have hlast : m + 1 ∈ Icc 1 (m + 1) := mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩
        have hcop := (hp _ hlast).coprime_pow_of_not_dvd (m := a (m + 1))
          (hc _ (mem_Ioc.mpr ⟨by omega, le_rfl⟩))
        rw [prod_Icc_succ_top (Nat.succ_pos m)] at hd
        exact ih (fun i hi => hp i (Icc_subset_Icc_right (Nat.le_succ m) hi)) htm
          (hcop.dvd_of_dvd_mul_right hd)
          (fun s hs => hc s (mem_Ioc.mpr ⟨(mem_Ioc.mp hs).1,
            (mem_Ioc.mp hs).2.trans (Nat.le_succ m)⟩))
      · have hteq : t = m + 1 := by omega
        simpa only [hteq] using hd
  have hprime_prefix : ∀ (m t : ℕ) (p a : ℕ → ℕ),
      (∀ i ∈ Icc 1 m, (p i).Prime) → t ≤ m → ∀ {x ρ : ℕ},
      1 < x → ρ.Prime →
      ρ ∣ x ^ (∏ i ∈ Icc 1 m, p i ^ a i) - 1 →
      (∀ s ∈ Ioc t m, ¬ Nat.ModEq (p s) ρ 1) →
      ρ ∣ x ^ (∏ i ∈ Icc 1 t, p i ^ a i) - 1 := by
    intro m t p a hp ht x ρ hx hρ hdiv hc
    have : Fact ρ.Prime := ⟨hρ⟩
    have hN : (∏ i ∈ Icc 1 m, p i ^ a i) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hp i hi).ne_zero
    have hpow : 1 < x ^ (∏ i ∈ Icc 1 m, p i ^ a i) := one_lt_pow₀ hx hN
    have hz : (x : ZMod ρ) ^ (∏ i ∈ Icc 1 m, p i ^ a i) = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff _ _ ρ).mpr
          ((Nat.modEq_iff_dvd' hpow.le).mpr hdiv).symm
    have hxz : (x : ZMod ρ) ≠ 0 := by
      intro hzero
      rw [hzero, zero_pow hN] at hz
      exact zero_ne_one hz
    have hd := orderOf_dvd_of_pow_eq_one hz
    have hord := ZMod.orderOf_dvd_card_sub_one hxz
    have hdt := hdvd_prefix m t (orderOf (x : ZMod ρ)) p a hp ht hd
      (fun s hs hsd => hc s hs
        ((Nat.modEq_iff_dvd' hρ.one_le).mpr (hsd.trans hord)).symm)
    have hzt := orderOf_dvd_iff_pow_eq_one.mp hdt
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp
    exact ((ZMod.natCast_eq_natCast_iff _ _ ρ).mp
      (by simpa only [Nat.cast_pow, Nat.cast_one] using hzt)).symm
  have hlast_le : ∀ ρ, ((Icc 1 m).filter (fun s => Nat.ModEq (p s) ρ 1)).sup id ≤ m :=
    fun ρ => Finset.sup_le fun s hs => (mem_Icc.mp (mem_filter.mp hs).1).2
  have hlast_class : ∀ ρ, ((((Icc 1 m).filter (fun s => Nat.ModEq (p s) ρ 1)).sup id) = 0 ∨
        Nat.ModEq (p (((Icc 1 m).filter (fun s => Nat.ModEq (p s) ρ 1)).sup id)) ρ 1) ∧
        ∀ s ∈ Ioc (((Icc 1 m).filter (fun s => Nat.ModEq (p s) ρ 1)).sup id) m,
          ¬ Nat.ModEq (p s) ρ 1 := by
    intro ρ
    let v := (Icc 1 m).filter (fun s => Nat.ModEq (p s) ρ 1)
    constructor
    · by_cases hv : v.Nonempty
      · obtain ⟨s, hs, heq⟩ := v.sup_mem_of_nonempty (f := id) hv
        have h : Nat.ModEq (p (v.sup id)) ρ 1 := by
          simpa only [← heq, id_eq] using (mem_filter.mp hs).2
        exact Or.inr h
      · left
        have hvempty : (Icc 1 m).filter (fun s => Nat.ModEq (p s) ρ 1) = ∅ :=
          not_nonempty_iff_eq_empty.mp hv
        simp [hvempty]
    · intro s hs hcong
      have hmem : s ∈ v := mem_filter.mpr ⟨mem_Icc.mpr
        ⟨by have := (mem_Ioc.mp hs).1; omega, (mem_Ioc.mp hs).2⟩, hcong⟩
      exact (not_le_of_gt (mem_Ioc.mp hs).1) (le_sup (f := id) hmem)
  have hB : ∀ j, ∀ ρ ∈ B j, P j ρ := by
    intro j ρ hρ
    obtain ⟨hρS, hρj⟩ := mem_filter.mp hρ
    have hclass := hlast_class ρ
    rw [← hρj]
    exact ⟨Nat.prime_of_mem_primeFactors hρS, hclass⟩
  have hsubU : ∀ t ≤ m, S.filter (fun ρ => f ρ ∈ Finset.range (t + 1)) ⊆
      (x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) - 1).primeFactors := by
    intro t ht ρ hρ
    obtain ⟨hρS, hρt⟩ := Finset.mem_filter.mp hρ
    have hρp := Nat.prime_of_mem_primeFactors hρS
    have hNt0 : (∏ s ∈ Finset.Icc 1 t, p s ^ a s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s hs => pow_ne_zero _
        (hp s (Finset.Icc_subset_Icc_right ht hs)).ne_zero
    have hpowt : 1 < x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) := one_lt_pow₀ hx hNt0
    refine Nat.mem_primeFactors.mpr ⟨hρp, ?_, ne_of_gt (Nat.sub_pos_of_lt hpowt)⟩
    have hdivS : ρ ∣ x ^ n - 1 := Nat.dvd_of_mem_primeFactors hρS
    have hdivm : ρ ∣ x ^ (∏ i ∈ Finset.Icc 1 m, p i ^ a i) - 1 := hdivS
    apply hprime_prefix m t p a hp ht hx hρp hdivm
    intro s hs
    exact (hlast_class ρ).2 s (Finset.mem_Ioc.mpr
      ⟨(Nat.le_of_lt_succ (Finset.mem_range.mp hρt)).trans_lt (Finset.mem_Ioc.mp hs).1,
        (Finset.mem_Ioc.mp hs).2⟩)
  have hfib : ∀ t, ∏ j ∈ Finset.range (t + 1), ∏ ρ ∈ B j, ρ =
      ∏ ρ ∈ S.filter (fun ρ => f ρ ∈ Finset.range (t + 1)), ρ := fun t =>
    Finset.prod_fiberwise_eq_prod_filter S (Finset.range (t + 1)) f id
  have hleU : ∀ t ≤ m, ∏ j ∈ Finset.range (t + 1), ∏ ρ ∈ B j, ρ ≤
      x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) - 1 := by
    intro t ht
    rw [hfib t]
    have hNt0 : (∏ s ∈ Finset.Icc 1 t, p s ^ a s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s hs => pow_ne_zero _
        (hp s (Finset.Icc_subset_Icc_right ht hs)).ne_zero
    have hpowt : 1 < x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) := one_lt_pow₀ hx hNt0
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt hpowt)
      ((Finset.prod_dvd_prod_of_subset _ _ id (hsubU t ht)).trans
        (Nat.prod_primeFactors_dvd _))
  set K : ℕ → ℕ := fun j => (B j).card
  refine ⟨K, ?_, ?_, ?_⟩
  · exact (card_eq_sum_card_fiberwise (f := f) (s := S) (t := range (m + 1))
      (fun ρ _ => mem_range.mpr (Nat.lt_succ_of_le (hlast_le ρ)))).symm
  · intro j hj i hi
    rw [hrw]
    exact (hnth_mem (P j) (B j) (hB j) hi).1.pos
  · by_cases hdiv : p α ∣ x ^ n - 1
    · rw [ite_eq_left hdiv]
      have hmemS : p α ∈ S :=
        Nat.mem_primeFactors.mpr ⟨hpα, hdiv, ne_of_gt (Nat.sub_pos_of_lt hpow1)⟩
      have hfeq : f (p α) = τ := hlastα
      have hmemB : p α ∈ B τ := Finset.mem_filter.mpr ⟨hmemS, hfeq⟩
      refine ⟨Finset.card_pos.mpr ⟨p α, hmemB⟩, ?_⟩
      intro t ht
      have hNt0 : (∏ s ∈ Finset.Icc 1 t, p s ^ a s) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s hs => pow_ne_zero _
          (hp s (Finset.Icc_subset_Icc_right ht hs)).ne_zero
      have hpowt : 1 < x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) := one_lt_pow₀ hx hNt0
      have h1le : 1 ≤ x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) := one_le_pow₀ (le_of_lt hx)
      by_cases hαt : α ≤ t
      · have hdivm : p α ∣ x ^ (∏ i ∈ Finset.Icc 1 m, p i ^ a i) - 1 := hdiv
        have hram : p α ^ (a α + 1) ∣ x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) - 1 :=
          prime_pow_succ_dvd_prefix_sub_one m p a hp hx hα hτα hfresh hdivm hαt ht
        have hPle : ∏ j ∈ Finset.range (t + 1),
              (if j = τ then (if K τ ≤ b then p α * R τ (K τ - 1) else R τ (K τ))
                else if j = α then p α ^ a α * R α (K α) else R j (K j)) ≤
            p α ^ a α * ∏ j ∈ Finset.range (t + 1), ∏ ρ ∈ B j, ρ := by
          have hper : ∀ j ∈ Finset.range (t + 1),
              (if j = τ then (if K τ ≤ b then p α * R τ (K τ - 1) else R τ (K τ))
                else if j = α then p α ^ a α * R α (K α) else R j (K j)) ≤
              (if j = α then p α ^ a α else 1) * ∏ ρ ∈ B j, ρ := by
            intro j _
            by_cases hjτ : j = τ
            · rw [hjτ]
              rw [ite_eq_left rfl, ite_eq_right hne, one_mul]
              by_cases hkb : K τ ≤ b
              · rw [ite_eq_left hkb, hR]
                exact block_le_of_mem_le (hB τ) hmemB
              · rw [ite_eq_right hkb, hR]
                exact hprod_nth (P τ) (B τ) (hB τ)
            · rw [ite_eq_right hjτ]
              by_cases hjα : j = α
              · rw [hjα]
                rw [ite_eq_left rfl, ite_eq_left rfl, hR]
                exact Nat.mul_le_mul_left _ (hprod_nth (P α) (B α) (hB α))
              · rw [ite_eq_right hjα, ite_eq_right hjα, hR, one_mul]
                exact hprod_nth (P j) (B j) (hB j)
          have hle2 := Finset.prod_le_prod hper
          rw [Finset.prod_mul_distrib] at hle2
          have hcprod : ∏ j ∈ Finset.range (t + 1),
              (if j = α then p α ^ a α else 1) = p α ^ a α := by
            rw [Finset.prod_ite_eq',
              ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hαt))]
          rw [hcprod] at hle2
          exact hle2
        have hτt : τ ≤ t := hτα.le.trans hαt
        have hUmem : p α ∈ S.filter (fun ρ => f ρ ∈ Finset.range (t + 1)) :=
          Finset.mem_filter.mpr ⟨hmemS, by
            rw [hfeq]
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hτt)⟩
        have hsplitU : ∏ ρ ∈ S.filter (fun ρ => f ρ ∈ Finset.range (t + 1)), ρ =
            p α * ∏ ρ ∈ (S.filter (fun ρ => f ρ ∈ Finset.range (t + 1))).erase (p α), ρ :=
          (Finset.mul_prod_erase _ _ hUmem).symm
        have hsubE : (S.filter (fun ρ => f ρ ∈ Finset.range (t + 1))).erase (p α) ⊆
            (x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) - 1).primeFactors := by
          intro ρ hρ
          exact hsubU t ht (Finset.mem_erase.mp hρ).2
        have herase_dvd :
            ∏ ρ ∈ (S.filter (fun ρ => f ρ ∈ Finset.range (t + 1))).erase (p α), ρ ∣
              x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) - 1 :=
          (Finset.prod_dvd_prod_of_subset _ _ id hsubE).trans
            (Nat.prod_primeFactors_dvd _)
        have hcopU : Nat.Coprime (p α ^ (a α + 1))
            (∏ ρ ∈ (S.filter (fun ρ => f ρ ∈ Finset.range (t + 1))).erase (p α), ρ) := by
          rw [Nat.coprime_prod_right_iff]
          intro ρ hρ
          have hρmem : ρ ∈ S.filter (fun ρ => f ρ ∈ Finset.range (t + 1)) :=
            (Finset.mem_erase.mp hρ).2
          have hρne : ρ ≠ p α := (Finset.mem_erase.mp hρ).1
          have hρprime : ρ.Prime := Nat.prime_of_mem_primeFactors
            (Finset.mem_filter.mp hρmem).1
          exact ((Nat.coprime_primes hpα hρprime).mpr hρne.symm).pow_left _
        have hdivPt : p α ^ a α * ∏ j ∈ Finset.range (t + 1), ∏ ρ ∈ B j, ρ ∣
            x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) - 1 := by
          have hexp : p α ^ a α *
              (p α * ∏ ρ ∈ (S.filter (fun ρ => f ρ ∈ Finset.range (t + 1))).erase (p α), ρ) =
              p α ^ (a α + 1) *
                ∏ ρ ∈ (S.filter (fun ρ => f ρ ∈ Finset.range (t + 1))).erase (p α), ρ := by
            rw [pow_succ']
            ring
          rw [hfib t, hsplitU, hexp]
          exact hcopU.mul_dvd_of_dvd_of_dvd hram herase_dvd
        have hleN : p α ^ a α * ∏ j ∈ Finset.range (t + 1), ∏ ρ ∈ B j, ρ ≤
            x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) - 1 :=
          Nat.le_of_dvd (Nat.sub_pos_of_lt hpowt) hdivPt
        omega
      · have hPle : ∏ j ∈ Finset.range (t + 1),
              (if j = τ then (if K τ ≤ b then p α * R τ (K τ - 1) else R τ (K τ))
                else if j = α then p α ^ a α * R α (K α) else R j (K j)) ≤
            ∏ j ∈ Finset.range (t + 1), ∏ ρ ∈ B j, ρ := by
          apply Finset.prod_le_prod
          intro j hj
          by_cases hjτ : j = τ
          · rw [hjτ]
            rw [ite_eq_left rfl]
            by_cases hkb : K τ ≤ b
            · rw [ite_eq_left hkb, hR]
              exact block_le_of_mem_le (hB τ) hmemB
            · rw [ite_eq_right hkb, hR]
              exact hprod_nth (P τ) (B τ) (hB τ)
          · rw [ite_eq_right hjτ]
            have hjle : j ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            have hjα : j ≠ α := by omega
            rw [ite_eq_right hjα, hR]
            exact hprod_nth (P j) (B j) (hB j)
        have hleU' := hleU t ht
        omega
    · rw [ite_eq_right hdiv]
      have hpαS : p α ∉ S := fun hmem => hdiv (Nat.dvd_of_mem_primeFactors hmem)
      have hpαB : p α ∉ B τ := fun hmem => hpαS (Finset.mem_filter.mp hmem).1
      have hcardτ : 0 < r τ (K τ) := by
        have hsP : ∀ ρ ∈ insert (p α) (B τ), P τ ρ := by
          intro ρ hρ
          rcases Finset.mem_insert.mp hρ with rfl | hmem
          · exact hPα
          · exact hB τ ρ hmem
        have hcard : (insert (p α) (B τ)).card = K τ + 1 := by
          rw [Finset.card_insert_of_notMem hpαB]
        have hlt : K τ < (insert (p α) (B τ)).card := by
          rw [hcard]
          exact Nat.lt_succ_self _
        have hmem := hnth_mem (P τ) (insert (p α) (B τ)) hsP hlt
        rw [hrw]
        exact hmem.1.pos
      refine ⟨hcardτ, ?_⟩
      intro t ht
      have h1le : 1 ≤ x ^ (∏ s ∈ Finset.Icc 1 t, p s ^ a s) := one_le_pow₀ (le_of_lt hx)
      have hPle : ∏ j ∈ Finset.range (t + 1),
            (if j = τ ∧ b < K τ then ∏ i ∈ (Finset.range (K τ + 1)).erase b, r τ i
              else R j (K j)) ≤
          ∏ j ∈ Finset.range (t + 1), ∏ ρ ∈ B j, ρ := by
        apply Finset.prod_le_prod
        intro j _
        by_cases hj : j = τ ∧ b < K τ
        · rw [ite_eq_left hj]
          obtain ⟨hjτ, hbk⟩ := hj
          rw [hjτ]
          simp only [hrw]
          exact block_le_of_not_mem (hB τ) hpαB hPα hbk hr hpα.pos
        · rw [ite_eq_right hj, hR]
          exact hprod_nth (P j) (B j) (hB j)
      have hleU' := hleU t ht
      omega

end MetaMathlibExt
