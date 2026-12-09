/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuples
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.NumberTheory.EulerProduct.Basic
import MathlibExt.NumberTheory.ArithmeticFunction.MultiplicativeSummable
import Mathlib.NumberTheory.LSeries.RiemannZeta
import MathlibExt.NumberTheory.ArithmeticFunction.CoprimalityIndicatorMultiplicativity

/-!
# Möbius-convolution series for the coprimality density

This module proves `MetaMathlibExt.coprimalityDensity_eq_tsum_moebius_conv`: for `2 ≤ k` (a
hypothesis the proof does not use) and a graph `G` on `Fin k` whose edges `(a, b)` satisfy
`a < b`, the coprimality density `A_G` equals the sum (`tsum`) of the series of
`(μ * δ_G)(n) / (n_1 ⋯ n_k)` over all `k`-tuples `n` of positive integers.

The proof groups the tuples by the product `N = n_1 ⋯ n_k` (`Nat.finMulAntidiag`). The resulting
one-variable function is multiplicative because `μ * δ_G` is multiplicative in the sense
of `coprimalityIndicator_mul`. At a prime power `p ^ e`, inclusion–exclusion over the edges
shows that it is `p ^ (-e)` times the sum of `(-1) ^ |F|` over the edge sets `F ⊆ E` that cover
exactly `e` vertices. Since `a < b` for every edge `(a, b)`, no edge set covers exactly one
vertex, so the same fibre sums of absolute values vanish at the primes and are at most
`2 ^ |E| / p ^ e` at `p ^ e`; from this the proof shows that the series converges absolutely
(`summable_of_prime_power_bound`), and Mathlib's Euler product
`EulerProduct.eulerProduct_tprod` yields the defining product of `coprimalityDensity`.

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 9 (`jis-2024-24.8.5-thm-9`).
-/

open Finset

namespace MetaMathlibExt

namespace CoprimalityDensityMoebiusConv

/-- The vertices met by a set of edges. -/
private def vset {k : ℕ} (F : Finset (Fin k × Fin k)) : Finset (Fin k) :=
  univ.filter fun i : Fin k => ∃ e ∈ F, e.1 = i ∨ e.2 = i

/-- The Möbius convolution `μ * δ_G` in all coordinates. -/
private noncomputable def conv {k : ℕ} (E : Finset (Fin k × Fin k)) (n : Fin k → ℕ) : ℝ :=
  ∑ d ∈ Fintype.piFinset (fun i => Nat.divisors (n i)),
    (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
      (coprimalityIndicator E (fun i => n i / d i) : ℝ)

/-- The indicator of `ν` being the indicator of the vertex set of `F`, as a product. -/
private def cind {k : ℕ} (F : Finset (Fin k × Fin k)) (ν : Fin k → ℕ) : ℝ :=
  ∏ i, if i ∈ vset F then (if ν i = 1 then 1 else 0) else (if ν i = 0 then 1 else 0)

private lemma coprime_iff_of_prime_pow {p a b : ℕ} (hp : p.Prime) (ha : ∃ x, a = p ^ x)
    (hb : ∃ y, b = p ^ y) : Nat.Coprime a b ↔ ¬ (p ∣ a ∧ p ∣ b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [hp.one_lt.ne']
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [hp.one_lt.ne']
  have h1 : p ∣ p ^ x := dvd_pow_self p hx.ne'
  have h2 : p ∣ p ^ y := dvd_pow_self p hy.ne'
  simp only [h1, h2, and_self, not_true_eq_false, iff_false]
  rw [Nat.coprime_pow_left_iff hx, Nat.coprime_pow_right_iff hy, Nat.coprime_self]
  exact hp.one_lt.ne'

-- Inclusion–exclusion over the edges.
private lemma ite_forall_edges_eq_sum {k : ℕ} (E : Finset (Fin k × Fin k)) (D : Fin k → Prop)
    [DecidablePred D] :
    (if ∀ e ∈ E, ¬ (D e.1 ∧ D e.2) then 1 else 0 : ℝ) =
      ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card *
        ∏ i, (if i ∈ vset F then (if D i then 1 else 0) else 1) := by
  have h1 : (if ∀ e ∈ E, ¬ (D e.1 ∧ D e.2) then 1 else 0 : ℝ) =
      ∏ e ∈ E, (-(if D e.1 ∧ D e.2 then 1 else 0) + 1) := by
    have h : ∏ e ∈ E, (-(if D e.1 ∧ D e.2 then 1 else 0) + 1 : ℝ) =
        ∏ e ∈ E, (if ¬ (D e.1 ∧ D e.2) then 1 else 0 : ℝ) :=
      prod_congr rfl fun e _ => by split_ifs <;> simp_all
    rw [h, prod_boole]
    congr 1
  rw [h1, prod_add]
  refine sum_congr rfl fun F _ => ?_
  rw [prod_const_one, mul_one, prod_neg]
  congr 1
  have h2 : ∀ i, (if i ∈ vset F then (if D i then 1 else 0) else 1 : ℝ) =
      if i ∈ vset F → D i then 1 else 0 := by
    intro i
    by_cases hi : i ∈ vset F <;> by_cases hD : D i <;> simp [hi, hD]
  simp only [h2, prod_boole, mem_univ, true_implies]
  congr 1
  apply propext
  simp only [vset, mem_filter, mem_univ, true_and]
  constructor
  · rintro h i ⟨e, he, rfl | rfl⟩
    exacts [(h e he).1, (h e he).2]
  · intro h e he
    exact ⟨h _ ⟨e, he, Or.inl rfl⟩, h _ ⟨e, he, Or.inr rfl⟩⟩

private lemma sum_divisors_moebius_mul {p : ℕ} (hp : p.Prime) (a : ℕ) (b : Prop) [Decidable b] :
    ∑ x ∈ (p ^ a).divisors, (ArithmeticFunction.moebius x : ℝ) *
        (if b then (if p ∣ p ^ a / x then 1 else 0) else 1) =
      if b then (if a = 1 then 1 else 0) else (if a = 0 then 1 else 0) := by
  rw [Nat.sum_divisors_prime_pow hp]
  rcases a with _ | a
  · simp [hp.one_lt.ne']
  rw [sum_range_succ', sum_range_succ']
  have hz : ∑ j ∈ range a, (ArithmeticFunction.moebius (p ^ (j + 1 + 1)) : ℝ) *
      (if b then (if p ∣ p ^ (a + 1) / p ^ (j + 1 + 1) then 1 else 0) else 1) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp
  rw [hz, zero_add, pow_zero, Nat.div_one, zero_add, Nat.pow_div (by omega) hp.pos, pow_one,
    ArithmeticFunction.moebius_apply_prime hp]
  have h1 : p ∣ p ^ (a + 1) := dvd_pow_self p (by omega)
  rcases a with _ | a
  · by_cases hb : b <;> simp [hb, hp.one_lt.ne']
  · by_cases hb : b <;> simp [hb, h1]

private lemma conv_prime_pow {k : ℕ} (E : Finset (Fin k × Fin k)) {p : ℕ} (hp : p.Prime)
    (ν : Fin k → ℕ) :
    conv E (fun i => p ^ ν i) = ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card * cind F ν := by
  have hδ : ∀ d ∈ Fintype.piFinset (fun i => Nat.divisors (p ^ ν i)),
      (coprimalityIndicator E (fun i => p ^ ν i / d i) : ℝ) =
        ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card *
          ∏ i, (if i ∈ vset F then (if p ∣ p ^ ν i / d i then 1 else 0) else 1) := by
    intro d hd
    rw [Fintype.mem_piFinset] at hd
    have hpow : ∀ i, ∃ x, p ^ ν i / d i = p ^ x := by
      intro i
      obtain ⟨j, hj, hdj⟩ := (Nat.dvd_prime_pow hp).1 (Nat.dvd_of_mem_divisors (hd i))
      exact ⟨ν i - j, by rw [hdj, Nat.pow_div hj hp.pos]⟩
    rw [← ite_forall_edges_eq_sum]
    unfold coprimalityIndicator
    push_cast
    congr 1
    apply propext
    exact forall₂_congr fun e _ => coprime_iff_of_prime_pow hp (hpow _) (hpow _)
  unfold conv
  rw [sum_congr rfl fun d hd => by rw [hδ d hd]]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun F _ => ?_
  have hc : cind F ν = ∏ i, ∑ x ∈ (p ^ ν i).divisors, (ArithmeticFunction.moebius x : ℝ) *
      (if i ∈ vset F then (if p ∣ p ^ ν i / x then 1 else 0) else 1) := by
    unfold cind
    refine prod_congr rfl fun i _ => ?_
    rw [sum_divisors_moebius_mul hp]
  rw [hc, prod_univ_sum, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [prod_mul_distrib]
  ring

private lemma sum_cind_antidiagonalTuple {k : ℕ} (F : Finset (Fin k × Fin k)) (e : ℕ) :
    ∑ ν ∈ Finset.Nat.antidiagonalTuple k e, cind F ν =
      if (vset F).card = e then 1 else 0 := by
  have h : ∀ ν, cind F ν = if (fun i => if i ∈ vset F then 1 else 0) = ν then 1 else 0 := by
    intro ν
    unfold cind
    have h' : ∀ i, (if i ∈ vset F then (if ν i = 1 then 1 else 0) else
        (if ν i = 0 then 1 else 0) : ℝ) = if (if i ∈ vset F then 1 else 0) = ν i then 1 else 0 := by
      intro i
      by_cases hi : i ∈ vset F <;> simp [hi, eq_comm]
    simp only [h', prod_boole, mem_univ, true_implies]
    congr 1
    exact propext funext_iff.symm
  simp only [h, sum_ite_eq, Finset.Nat.mem_antidiagonalTuple]
  congr 1
  apply propext
  simp

private lemma sum_finMulAntidiag_prime_pow {k : ℕ} {p : ℕ} (hp : p.Prime) (e : ℕ)
    (φ : (Fin k → ℕ) → ℝ) :
    ∑ n ∈ Nat.finMulAntidiag k (p ^ e), φ n =
      ∑ ν ∈ Finset.Nat.antidiagonalTuple k e, φ (fun i => p ^ ν i) := by
  symm
  refine sum_nbij' (fun ν i => p ^ ν i) (fun n i => (n i).factorization p) ?_ ?_ ?_ ?_ ?_
  · intro ν hν
    rw [Finset.Nat.mem_antidiagonalTuple] at hν
    rw [Nat.mem_finMulAntidiag, prod_pow_eq_pow_sum, hν]
    exact ⟨rfl, pow_ne_zero _ hp.ne_zero⟩
  · intro n hn
    rw [Finset.Nat.mem_antidiagonalTuple]
    have h0 : ∀ i ∈ univ, n i ≠ 0 := fun i _ => Nat.ne_zero_of_mem_finMulAntidiag hn i
    have h := congrArg (fun m => m.factorization p) (Nat.prod_eq_of_mem_finMulAntidiag hn)
    simpa [Nat.factorization_prod h0, hp.factorization_self] using h
  · intro ν _
    funext i
    simp [hp.factorization_self]
  · intro n hn
    funext i
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (Nat.dvd_of_mem_finMulAntidiag hn i)
    simp [hj, hp.factorization_self]
  · intro _ _
    rfl

/-- The summand `(μ * δ_G)(n) / (n_1 ⋯ n_k)`. -/
private noncomputable def term {k : ℕ} (E : Finset (Fin k × Fin k)) (n : Fin k → ℕ) : ℝ :=
  conv E n / ∏ i, (n i : ℝ)

private lemma prod_cast_prime_pow {k : ℕ} {p e : ℕ} {ν : Fin k → ℕ}
    (hν : ν ∈ Finset.Nat.antidiagonalTuple k e) :
    ∏ i, (((p ^ ν i : ℕ)) : ℝ) = (p : ℝ) ^ e := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hν
  push_cast
  rw [prod_pow_eq_pow_sum, hν]

private lemma cind_nonneg {k : ℕ} (F : Finset (Fin k × Fin k)) (ν : Fin k → ℕ) :
    0 ≤ cind F ν :=
  prod_nonneg fun i _ => by split_ifs <;> norm_num

private lemma sum_term_prime_pow {k : ℕ} (E : Finset (Fin k × Fin k)) {p : ℕ} (hp : p.Prime)
    (e : ℕ) :
    ∑ n ∈ Nat.finMulAntidiag k (p ^ e), term E n =
      (∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card * (if (vset F).card = e then 1 else 0)) /
        (p : ℝ) ^ e := by
  rw [sum_finMulAntidiag_prime_pow hp]
  unfold term
  rw [sum_congr rfl fun ν hν => by rw [prod_cast_prime_pow hν, conv_prime_pow E hp], ← sum_div,
    sum_comm]
  congr 1
  refine sum_congr rfl fun F _ => ?_
  rw [← mul_sum, sum_cind_antidiagonalTuple]

private lemma sum_abs_term_prime_pow_le {k : ℕ} (E : Finset (Fin k × Fin k)) {p : ℕ}
    (hp : p.Prime) (e : ℕ) :
    ∑ n ∈ Nat.finMulAntidiag k (p ^ e), |term E n| ≤
      (∑ F ∈ E.powerset, (if (vset F).card = e then 1 else 0 : ℝ)) / (p : ℝ) ^ e := by
  rw [sum_finMulAntidiag_prime_pow hp]
  unfold term
  have hp0 : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast hp.pos) e
  rw [sum_congr rfl fun ν hν => by rw [prod_cast_prime_pow hν, conv_prime_pow E hp, abs_div,
    abs_of_pos hp0], ← sum_div]
  refine div_le_div_of_nonneg_right ?_ hp0.le
  calc ∑ ν ∈ Finset.Nat.antidiagonalTuple k e,
        |∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card * cind F ν|
      ≤ ∑ ν ∈ Finset.Nat.antidiagonalTuple k e, ∑ F ∈ E.powerset, cind F ν := by
        refine sum_le_sum fun ν _ => (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine sum_congr rfl fun F _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (cind_nonneg _ _)]
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun F _ => sum_cind_antidiagonalTuple F e

private lemma prod_gcd_eq {k M N : ℕ} (hMN : Nat.Coprime M N) {n : Fin k → ℕ}
    (hn : n ∈ Nat.finMulAntidiag k (M * N)) :
    ∏ i, Nat.gcd (n i) M = M ∧ ∏ i, Nat.gcd (n i) N = N := by
  have hMN0 : M * N ≠ 0 := (Nat.mem_finMulAntidiag.1 hn).2
  have hsplit : ∀ i, Nat.gcd (n i) M * Nat.gcd (n i) N = n i := fun i => by
    rw [← Nat.Coprime.gcd_mul (n i) hMN]
    exact Nat.gcd_eq_left (Nat.dvd_of_mem_finMulAntidiag hn i)
  set A := ∏ i, Nat.gcd (n i) M with hAdef
  set B := ∏ i, Nat.gcd (n i) N with hBdef
  have hAB : A * B = M * N := by
    rw [hAdef, hBdef, ← prod_mul_distrib]
    simp only [hsplit]
    exact Nat.prod_eq_of_mem_finMulAntidiag hn
  have hA : A ∣ M := by
    have hcop : Nat.Coprime A N := Nat.Coprime.prod_left fun i _ =>
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) hMN
    exact hcop.dvd_of_dvd_mul_right (hAB ▸ dvd_mul_right _ _)
  have hB : B ∣ N := by
    have hcop : Nat.Coprime B M := Nat.Coprime.prod_left fun i _ =>
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) hMN.symm
    exact hcop.dvd_of_dvd_mul_left (hAB ▸ dvd_mul_left _ _)
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := hB
  have hAB0 : 0 < A * B := Nat.pos_of_ne_zero (hAB ▸ hMN0)
  have huv : u * v = 1 := by
    refine Nat.eq_of_mul_eq_mul_left hAB0 ?_
    calc A * B * (u * v) = (A * u) * (B * v) := by ring
      _ = A * B * 1 := by rw [← hu, ← hv, hAB, mul_one]
  exact ⟨by rw [hu, Nat.eq_one_of_mul_eq_one_right huv, mul_one],
    by rw [hv, Nat.eq_one_of_mul_eq_one_left huv, mul_one]⟩

private lemma sum_finMulAntidiag_mul {k : ℕ} (φ : (Fin k → ℕ) → ℝ)
    (hφ : ∀ a b : Fin k → ℕ, Nat.Coprime (∏ i, a i) (∏ i, b i) → φ (a * b) = φ a * φ b)
    {M N : ℕ} (hMN : Nat.Coprime M N) :
    ∑ n ∈ Nat.finMulAntidiag k (M * N), φ n =
      (∑ a ∈ Nat.finMulAntidiag k M, φ a) * ∑ b ∈ Nat.finMulAntidiag k N, φ b := by
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_nbij' (fun x => x.1 * x.2)
    (fun n => (fun i => Nat.gcd (n i) M, fun i => Nat.gcd (n i) N)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    rw [mem_product, Nat.mem_finMulAntidiag, Nat.mem_finMulAntidiag] at h
    rw [Nat.mem_finMulAntidiag]
    refine ⟨?_, mul_ne_zero h.1.2 h.2.2⟩
    simp only [Pi.mul_apply, prod_mul_distrib, h.1.1, h.2.1]
  · intro n hn
    have hMN0 := (Nat.mem_finMulAntidiag.1 hn).2
    obtain ⟨hA, hB⟩ := prod_gcd_eq hMN hn
    rw [mem_product, Nat.mem_finMulAntidiag, Nat.mem_finMulAntidiag]
    exact ⟨⟨hA, left_ne_zero_of_mul hMN0⟩, ⟨hB, right_ne_zero_of_mul hMN0⟩⟩
  · rintro ⟨a, b⟩ h
    rw [mem_product] at h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change Nat.gcd (a i * b i) M = a i
      rw [Nat.Coprime.gcd_mul_right_cancel _
        (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_finMulAntidiag h.2 i) hMN.symm)]
      exact Nat.gcd_eq_left (Nat.dvd_of_mem_finMulAntidiag h.1 i)
    · change Nat.gcd (a i * b i) N = b i
      rw [Nat.Coprime.gcd_mul_left_cancel _
        (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_finMulAntidiag h.1 i) hMN)]
      exact Nat.gcd_eq_left (Nat.dvd_of_mem_finMulAntidiag h.2 i)
  · intro n hn
    funext i
    change Nat.gcd (n i) M * Nat.gcd (n i) N = n i
    rw [← Nat.Coprime.gcd_mul (n i) hMN]
    exact Nat.gcd_eq_left (Nat.dvd_of_mem_finMulAntidiag hn i)
  · rintro ⟨a, b⟩ h
    rw [mem_product] at h
    refine (hφ a b ?_).symm
    rw [Nat.prod_eq_of_mem_finMulAntidiag h.1, Nat.prod_eq_of_mem_finMulAntidiag h.2]
    exact hMN

private lemma conv_mul {k : ℕ} (E : Finset (Fin k × Fin k)) (a b : Fin k → ℕ)
    (hab : Nat.Coprime (∏ i, a i) (∏ i, b i)) : conv E (a * b) = conv E a * conv E b := by
  have cross : ∀ i j, Nat.Coprime (a i) (b j) := fun i j =>
    Nat.Coprime.of_dvd (dvd_prod_of_mem a (mem_univ i)) (dvd_prod_of_mem b (mem_univ j)) hab
  unfold conv
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_nbij' (fun x => x.1 * x.2)
    (fun d => (fun i => Nat.gcd (d i) (a i), fun i => Nat.gcd (d i) (b i))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, d'⟩ h
    rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at h
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨h1, h1'⟩ := Nat.mem_divisors.1 (h.1 i)
    obtain ⟨h2, h2'⟩ := Nat.mem_divisors.1 (h.2 i)
    exact Nat.mem_divisors.2 ⟨mul_dvd_mul h1 h2, mul_ne_zero h1' h2'⟩
  · intro d hd
    rw [Fintype.mem_piFinset] at hd
    rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    have h0 : ∀ i, a i * b i ≠ 0 := fun i => (Nat.mem_divisors.1 (hd i)).2
    exact ⟨fun i => Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, left_ne_zero_of_mul (h0 i)⟩,
      fun i => Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, right_ne_zero_of_mul (h0 i)⟩⟩
  · rintro ⟨d, d'⟩ h
    rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at h
    have hd : ∀ i, d i ∣ a i := fun i => Nat.dvd_of_mem_divisors (h.1 i)
    have hd' : ∀ i, d' i ∣ b i := fun i => Nat.dvd_of_mem_divisors (h.2 i)
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change Nat.gcd (d i * d' i) (a i) = d i
      rw [Nat.Coprime.gcd_mul_right_cancel _ ((cross i i).symm.coprime_dvd_left (hd' i))]
      exact Nat.gcd_eq_left (hd i)
    · change Nat.gcd (d i * d' i) (b i) = d' i
      rw [Nat.Coprime.gcd_mul_left_cancel _ ((cross i i).coprime_dvd_left (hd i))]
      exact Nat.gcd_eq_left (hd' i)
  · intro d hd
    rw [Fintype.mem_piFinset] at hd
    funext i
    change Nat.gcd (d i) (a i) * Nat.gcd (d i) (b i) = d i
    rw [← Nat.Coprime.gcd_mul (d i) (cross i i)]
    exact Nat.gcd_eq_left (Nat.dvd_of_mem_divisors (hd i))
  · rintro ⟨d, d'⟩ h
    rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at h
    have hd : ∀ i, d i ∣ a i := fun i => Nat.dvd_of_mem_divisors (h.1 i)
    have hd' : ∀ i, d' i ∣ b i := fun i => Nat.dvd_of_mem_divisors (h.2 i)
    have hμ : ∀ i, (ArithmeticFunction.moebius (d i * d' i) : ℝ) =
        (ArithmeticFunction.moebius (d i) : ℝ) * (ArithmeticFunction.moebius (d' i) : ℝ) := by
      intro i
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (((cross i i).coprime_dvd_left (hd i)).coprime_dvd_right (hd' i))]
      push_cast
      ring
    have hdiv : (fun i => (a * b) i / (d * d') i) = fun i => a i / d i * (b i / d' i) := by
      funext i
      exact Nat.mul_div_mul_comm (hd i) (hd' i)
    have hcop : Nat.Coprime (∏ i, a i / d i) (∏ i, b i / d' i) :=
      Nat.Coprime.of_dvd (prod_dvd_prod_of_dvd _ _ fun i _ => Nat.div_dvd_of_dvd (hd i))
        (prod_dvd_prod_of_dvd _ _ fun i _ => Nat.div_dvd_of_dvd (hd' i)) hab
    change (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
        (coprimalityIndicator E (fun i => a i / d i) : ℝ) *
        ((∏ i, (ArithmeticFunction.moebius (d' i) : ℝ)) *
          (coprimalityIndicator E (fun i => b i / d' i) : ℝ)) =
      (∏ i, (ArithmeticFunction.moebius (d i * d' i) : ℝ)) *
        (coprimalityIndicator E (fun i => (a * b) i / (d * d') i) : ℝ)
    rw [hdiv, coprimalityIndicator_mul E _ _ hcop]
    simp only [hμ, prod_mul_distrib]
    push_cast
    ring

private lemma term_mul {k : ℕ} (E : Finset (Fin k × Fin k)) (a b : Fin k → ℕ)
    (hab : Nat.Coprime (∏ i, a i) (∏ i, b i)) : term E (a * b) = term E a * term E b := by
  unfold term
  rw [conv_mul E a b hab, div_mul_div_comm, ← prod_mul_distrib]
  simp only [Pi.mul_apply, Nat.cast_mul]

private lemma term_one {k : ℕ} (E : Finset (Fin k × Fin k)) : term E (fun _ => 1) = 1 := by
  unfold term conv coprimalityIndicator
  simp [Fintype.piFinset_singleton]

private lemma card_vset_ne_one {k : ℕ} {E : Finset (Fin k × Fin k)} (hE : ∀ e ∈ E, e.1 < e.2)
    {F : Finset (Fin k × Fin k)} (hF : F ⊆ E) : (vset F).card ≠ 1 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [vset]
  · have h1 : x.1 ∈ vset F := by
      simp only [vset, mem_filter, mem_univ, true_and]
      exact ⟨x, hx, Or.inl rfl⟩
    have h2 : x.2 ∈ vset F := by
      simp only [vset, mem_filter, mem_univ, true_and]
      exact ⟨x, hx, Or.inr rfl⟩
    have : 1 < (vset F).card := one_lt_card.2 ⟨_, h1, _, h2, (hE x (hF hx)).ne⟩
    omega

private lemma mem_fiber_iff {k N : ℕ} {n : Fin k → ℕ} :
    n ∈ (Nat.finMulAntidiag k N).image (fun m i => m i - 1) ↔ ∏ i, (n i + 1) = N := by
  constructor
  · intro hn
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hn
    have hpos : ∀ i, m i - 1 + 1 = m i := fun i =>
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Nat.ne_zero_of_mem_finMulAntidiag hm i))
    simp only [hpos]
    exact Nat.prod_eq_of_mem_finMulAntidiag hm
  · intro h
    refine mem_image.2 ⟨fun i => n i + 1, ?_, ?_⟩
    · rw [Nat.mem_finMulAntidiag]
      exact ⟨h, h ▸ prod_ne_zero_iff.2 fun i _ => Nat.succ_ne_zero _⟩
    · funext i
      simp

private lemma sum_fiber {k N : ℕ} (φ : (Fin k → ℕ) → ℝ) :
    ∑ n ∈ (Nat.finMulAntidiag k N).image (fun m i => m i - 1), φ (fun i => n i + 1) =
      ∑ m ∈ Nat.finMulAntidiag k N, φ m := by
  have hpos : ∀ m ∈ Nat.finMulAntidiag k N, ∀ i, m i - 1 + 1 = m i := fun m hm i =>
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Nat.ne_zero_of_mem_finMulAntidiag hm i))
  rw [sum_image]
  · refine sum_congr rfl fun m hm => ?_
    simp only [hpos m hm]
  · intro m hm m' hm' h
    funext i
    have := congrFun h i
    rw [← hpos m hm i, ← hpos m' hm' i]
    exact congrArg (· + 1) this

-- Share the absolute-convergence estimates with the finite inclusion–exclusion corollary.
private theorem summable_abs_density_terms {k : ℕ} (E : Finset (Fin k × Fin k))
    (hE : ∀ e ∈ E, e.1 < e.2) :
    (Summable fun N : ℕ => ∑ m ∈ Nat.finMulAntidiag k N, |term E m|) ∧
      Summable (fun n : Fin k → ℕ => |term E (fun i => n i + 1)|) := by
  set Ga : ℕ → ℝ := fun N => ∑ m ∈ Nat.finMulAntidiag k N, |term E m| with hGadef
  have hGa1 : Ga 1 = 1 := by
    simp only [hGadef, Nat.finMulAntidiag_one, sum_singleton, term_one, abs_one]
  have hGamul : ∀ {m n : ℕ}, Nat.Coprime m n → Ga (m * n) = Ga m * Ga n := fun hmn =>
    sum_finMulAntidiag_mul _ (fun a b hab => by rw [term_mul E a b hab, abs_mul]) hmn
  have hGa_nonneg : ∀ N, 0 ≤ Ga N := fun N => sum_nonneg fun _ _ => abs_nonneg _
  let Gc : ArithmeticFunction ℂ :=
    ⟨fun N => ((Ga N : ℝ) : ℂ), by simp [hGadef, Nat.finMulAntidiag_zero_right]⟩
  have hGc : ∀ N, Gc N = ((Ga N : ℝ) : ℂ) := fun _ => rfl
  have hGc_mult : Gc.IsMultiplicative :=
    ⟨by rw [hGc, hGa1]; simp, fun hmn => by rw [hGc, hGc, hGc, hGamul hmn]; push_cast; ring⟩
  have hsumGa : Summable Ga := by
    have h := summable_of_prime_power_bound hGc_mult (b := fun n : ℕ => 1 / (n : ℝ) ^ 2)
      (d := fun e : ℕ => 2 ^ E.card * 2 * (1 / 2 : ℝ) ^ e)
      (Real.summable_one_div_nat_pow.2 one_lt_two) (summable_geometric_two.mul_left _)
      (fun n => by positivity) (fun e => by positivity) ?_
    · refine h.congr fun N => ?_
      rw [hGc, Complex.norm_real, Real.norm_of_nonneg (hGa_nonneg N)]
    · intro p e hp
      rw [hGc, Complex.norm_real, Real.norm_of_nonneg (hGa_nonneg _)]
      refine (sum_abs_term_prime_pow_le E hp (e + 1)).trans ?_
      rcases e with _ | e
      · have h0 : ∑ F ∈ E.powerset, (if (vset F).card = 0 + 1 then 1 else 0 : ℝ) = 0 :=
          sum_eq_zero fun F hF => ite_eq_right (card_vset_ne_one hE (mem_powerset.1 hF))
        rw [h0, zero_div]
        positivity
      · have hS : ∑ F ∈ E.powerset, (if (vset F).card = e + 1 + 1 then 1 else 0 : ℝ) ≤
            2 ^ E.card := by
          calc _ ≤ ∑ F ∈ E.powerset, (1 : ℝ) := sum_le_sum fun F _ => by split_ifs <;> norm_num
            _ = 2 ^ E.card := by simp [card_powerset]
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have h2e : (2 : ℝ) ^ e ≤ (p : ℝ) ^ e := pow_le_pow_left₀ (by norm_num) hp2 e
        calc _ ≤ (2 : ℝ) ^ E.card / (p : ℝ) ^ (e + 1 + 1) :=
              div_le_div_of_nonneg_right hS (by positivity)
          _ = 2 ^ E.card / ((p : ℝ) ^ 2 * (p : ℝ) ^ e) := by ring
          _ ≤ 2 ^ E.card / ((p : ℝ) ^ 2 * 2 ^ e) := by gcongr
          _ = 1 / (p : ℝ) ^ 2 * (2 ^ E.card * 2 * (1 / 2) ^ (e + 1)) := by
              rw [one_div_pow]
              field_simp
              ring
  set P : (Fin k → ℕ) → ℕ := fun n => ∏ i, (n i + 1)
  have hsumF : Summable (fun n : Fin k → ℕ => |term E (fun i => n i + 1)|) := by
    refine summable_of_sum_le (c := ∑' N, Ga N) (fun n => abs_nonneg _) fun u => ?_
    calc ∑ n ∈ u, |term E (fun i => n i + 1)|
        = ∑ N ∈ u.image P, ∑ n ∈ u with P n = N, |term E (fun i => n i + 1)| :=
          (sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem P hn) _).symm
      _ ≤ ∑ N ∈ u.image P, Ga N := by
          refine sum_le_sum fun N _ => ?_
          rw [hGadef]
          dsimp only
          rw [← sum_fiber (fun m => |term E m|)]
          refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => abs_nonneg _)
          rw [mem_filter] at hn
          exact mem_fiber_iff.2 hn.2
      _ ≤ ∑' N, Ga N := Summable.sum_le_tsum _ (fun N _ => hGa_nonneg N) hsumGa
  exact ⟨hsumGa, hsumF⟩

end CoprimalityDensityMoebiusConv

-- The hypothesis `2 ≤ k` of the source is not needed for the series identity.
open CoprimalityDensityMoebiusConv in
set_option linter.unusedVariables false in
/-- **Möbius-convolution series for the coprimality density.** Let $k \ge 2$, let $E$ be a set of
pairs $(a, b)$ with $1 \le a < b \le k$, let $G$ be the graph on $\{1, \dots, k\}$ with edge set
$E$, and let $A_G$ be its coprimality density. Let $\delta_G(n_1, \dots, n_k)$ be $1$ if
$\gcd(n_a, n_b) = 1$ for every $(a, b) \in E$, and $0$ otherwise, and for a tuple
$n = (n_1, \dots, n_k)$ of positive integers let
$$(\mu * \delta_G)(n) = \sum_{d_1 \mid n_1, \dots, d_k \mid n_k}
\mu(d_1) \cdots \mu(d_k) \, \delta_G(n_1/d_1, \dots, n_k/d_k),$$
the sum running over positive divisors $d_i$ of $n_i$, where $\mu$ is the Möbius function. Then
$$A_G = \sum_{n_1, \dots, n_k \ge 1} \frac{(\mu * \delta_G)(n)}{n_1 \cdots n_k}.$$

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 9 (`jis-2024-24.8.5-thm-9`). -/
public theorem coprimalityDensity_eq_tsum_moebius_conv {k : ℕ} (hk : 2 ≤ k)
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2) :
    coprimalityDensity E =
      ∑' n : Fin k → ℕ,
        (∑ d ∈ Fintype.piFinset (fun i => Nat.divisors (n i + 1)),
            (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
              (coprimalityIndicator E (fun i => (n i + 1) / d i) : ℝ)) /
          ∏ i, ((n i : ℝ) + 1) := by
  set G : ℕ → ℝ := fun N => ∑ m ∈ Nat.finMulAntidiag k N, term E m with hGdef
  have hfun : (fun n : Fin k → ℕ => (∑ d ∈ Fintype.piFinset (fun i => Nat.divisors (n i + 1)),
            (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
              (coprimalityIndicator E (fun i => (n i + 1) / d i) : ℝ)) /
          ∏ i, ((n i : ℝ) + 1)) = fun n => term E (fun i => n i + 1) := by
    funext n
    unfold term conv
    push_cast
    rfl
  rw [hfun]
  have hG1 : G 1 = 1 := by
    simp only [hGdef, Nat.finMulAntidiag_one, sum_singleton, term_one]
  have hGmul : ∀ {m n : ℕ}, Nat.Coprime m n → G (m * n) = G m * G n := fun hmn =>
    sum_finMulAntidiag_mul _ (term_mul E) hmn
  have hG0 : G 0 = 0 := by
    simp [hGdef, Nat.finMulAntidiag_zero_right]
  obtain ⟨hsumGa, hsumF⟩ := summable_abs_density_terms E hE
  have hsumG : Summable (fun N => ‖G N‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun N => abs_sum_le_sum_abs _ _) hsumGa
  have heuler := EulerProduct.eulerProduct_tprod hG1 hGmul hsumG hG0
  set P : (Fin k → ℕ) → ℕ := fun n => ∏ i, (n i + 1)
  have hfib := (hsumF.of_abs.hasSum).tsum_fiberwise P
  have hfib' : (fun N => ∑' b : ↑(P ⁻¹' {N}), term E (fun i => (b : Fin k → ℕ) i + 1)) = G := by
    funext N
    have hset : P ⁻¹' {N} = ↑((Nat.finMulAntidiag k N).image (fun m i => m i - 1)) := by
      ext n
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_coe]
      exact mem_fiber_iff.symm
    rw [hset, Finset.tsum_subtype' _ (fun n : Fin k → ℕ => term E (fun i => n i + 1)), sum_fiber]
  rw [hfib'] at hfib
  rw [← hfib.tsum_eq, ← heuler]
  unfold coprimalityDensity
  refine tprod_congr fun p => ?_
  have hp : (p : ℕ).Prime := p.prop
  have hcard : ∀ F : Finset (Fin k × Fin k), (vset F).card ≤ k := fun F =>
    (card_le_univ _).trans (Fintype.card_fin k).le
  rw [tsum_eq_sum (s := range (k + 1))]
  · simp only [hGdef, sum_term_prime_pow E hp, sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun F _ => ?_
    have hc : (vset F).card ∈ range (k + 1) := mem_range.2 (Nat.lt_succ_of_le (hcard F))
    simp only [mul_ite, mul_one, mul_zero, ite_div, zero_div]
    rw [sum_ite_eq, ite_eq_left hc]
    rfl
  · intro e he
    rw [mem_range, not_lt] at he
    simp only [hGdef, sum_term_prime_pow E hp]
    rw [sum_eq_zero fun F _ => ?_, zero_div]
    rw [ite_eq_right (by have := hcard F; omega), mul_zero]

open CoprimalityDensityMoebiusConv in
/-- **The Möbius series for pairwise non-coprime tuples equals the inclusion–exclusion sum.**
Let $k \ge 2$. For a $k$-tuple $n = (n_1, \dots, n_k)$ of positive integers let $\beta(n) = 1$
if the number of coprime pairs of $n$ is $0$, that is, if $\gcd(n_i, n_j) \ne 1$ for all
$1 \le i < j \le k$, and $\beta(n) = 0$ otherwise. Let
$(\mu * \beta)(n) = \sum_{d_1 \mid n_1, \dots, d_k \mid n_k} \mu(d_1) \cdots \mu(d_k)\,
\beta(n_1/d_1, \dots, n_k/d_k)$, where $\mu$ is the Möbius function. Then
$$
\sum_{n} \frac{(\mu * \beta)(n)}{n_1 \cdots n_k}
  = \sum_{j=0}^{k(k-1)/2} (-1)^j \sum_{|E| = j} A_E,
$$
where the left sum runs over all $k$-tuples $n$ of positive integers, the inner sum on the right
runs over all sets $E$ of $j$ pairs $(i, i')$ with $1 \le i < i' \le k$, and $A_E$ is the
coprimality density of the graph on $\{1, \dots, k\}$ with edge set $E$.

In the source the common value is the density $C_k$ of pairwise non-coprime $k$-tuples. The
asymptotic count of such tuples is the case $r = 0$ of the count of $k$-tuples with exactly $r$
coprime pairs.

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Corollary 12 (`jis-2024-24.8.5-cor-12`). -/
public theorem pairwise_non_coprime_density_eq_tsum_moebius_conv {k : ℕ}
    (hk : 2 ≤ k) :
    ∑' n : Fin k → ℕ,
        (∑ d ∈ Fintype.piFinset (fun i => Nat.divisors (n i + 1)),
            (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
              (if coprimePairCount (fun i => (n i + 1) / d i) = 0 then 1 else 0)) /
          ∏ i, ((n i : ℝ) + 1) =
      ∑ j ∈ range (k * (k - 1) / 2 + 1), (-1 : ℝ) ^ j *
        ∑ E ∈ (univ.filter fun e : Fin k × Fin k => e.1 < e.2).powersetCard j,
          coprimalityDensity E := by
  classical
  let edges : Finset (Fin k × Fin k) := univ.filter fun e => e.1 < e.2
  let sizes := range (k * (k - 1) / 2 + 1)
  let g (E : Finset (Fin k × Fin k)) (n : Fin k → ℕ) := term E (fun i => n i + 1)
  let b (n : Fin k → ℕ) : ℝ :=
    (∑ d ∈ Fintype.piFinset (fun i => Nat.divisors (n i + 1)),
      (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
        (if coprimePairCount (fun i => (n i + 1) / d i) = 0 then 1 else 0)) /
      ∏ i, ((n i : ℝ) + 1)
  change (∑' n, b n) = ∑ j ∈ sizes, (-1 : ℝ) ^ j *
    ∑ E ∈ edges.powersetCard j, coprimalityDensity E
  have hedge (j : ℕ) {E : Finset (Fin k × Fin k)} (hE : E ∈ edges.powersetCard j) :
      ∀ e ∈ E, e.1 < e.2 := by
    intro e he
    have he' : e ∈ edges := (mem_powersetCard.mp hE).1 he
    exact (mem_filter.mp he').2
  have hsize : Icc 0 (k * (k - 1) / 2) = sizes := by
    ext j
    simp [sizes, Nat.lt_succ_iff]
  have hind (n : Fin k → ℕ) : (if coprimePairCount n = 0 then 1 else 0 : ℝ) =
      ∑ j ∈ sizes, (-1 : ℝ) ^ j *
        ∑ E ∈ edges.powersetCard j, (coprimalityIndicator E n : ℝ) := by
    have h := exactly_coprime_pairs_inclusion_exclusion hk 0 n
    rw [hsize] at h
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
    have hR := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at hR
    exact hR
  -- Convolution is linear in the indicator; all sums at a single tuple are finite.
  have hpoint (n : Fin k → ℕ) : b n =
      ∑ j ∈ sizes, (-1 : ℝ) ^ j * ∑ E ∈ edges.powersetCard j, g E n := by
    simp only [b, g, term, conv, Nat.cast_add, Nat.cast_one, hind, sum_div, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun E _ => sum_congr rfl fun d _ => ?_
    ring
  have hs (j : ℕ) (E : Finset (Fin k × Fin k)) (hE : E ∈ edges.powersetCard j) :
      Summable (g E) := (summable_abs_density_terms E (hedge j hE)).2.of_abs
  have hgroup (j : ℕ) : Summable (fun n : Fin k → ℕ =>
      (-1 : ℝ) ^ j * ∑ E ∈ edges.powersetCard j, g E n) :=
    (summable_sum fun E hE => hs j E hE).mul_left _
  rw [tsum_congr hpoint, Summable.tsum_finsetSum (fun j _ => hgroup j)]
  refine sum_congr rfl fun j _ => ?_
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun E hE => hs j E hE)]
  congr 1
  refine sum_congr rfl fun E hE => ?_
  simpa only [g, term, conv, Nat.cast_add, Nat.cast_one] using
    (coprimalityDensity_eq_tsum_moebius_conv hk E (hedge j hE)).symm

end MetaMathlibExt
