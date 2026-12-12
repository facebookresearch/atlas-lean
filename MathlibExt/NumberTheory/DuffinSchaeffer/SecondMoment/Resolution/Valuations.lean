/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.Basic
public import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.Anatomy
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Squarefree

/-!
# Resolution of a minimal counterexample: the parts $n^+$ and $n^-$

Let $N \ge 1$. For $n$ with $|\nu_p(n) - \nu_p(N)| \le 1$ for all primes $p$ (`NearN N n`) we set
$n^+ = n/\gcd(n, N)$ (`upPart`) and $n^- = N/\gcd(n, N)$ (`downPart`), so that $n n^- = N n^+$.
For a pair $(v, w)$ with $|\nu_p(v) - \nu_p(N)| + |\nu_p(w) - \nu_p(N)| \le 1$ for all $p$
(property (3) of Proposition 2.1 of M. Hauke-Treuer, S. Vazquez and A. Walker, *Proving the
Duffin–Schaeffer conjecture without GCD graphs*, arXiv:2404.15123v2), we prove
$\gcd(v, w) N = \gcd(v, N)\gcd(w, N)$, hence $w = \gcd(v, w)\, v^- w^+$ and
$vw/\gcd(v, w)^2 = v^+ v^- w^+ w^-$, and the bound
$\varphi(v)/(v v^-) \le \prod_{p \mid v^-} \frac1p \prod_{p \mid N,\ p \nmid v^-}(1 - \frac1p)$.
These are the arithmetic facts of their Section 5.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment

open Finset Real

/-- **The excess part $n^+$.** For natural numbers $N$, $n$, `upPart N n` is
$n/\gcd(n, N)$; when $N, n \ge 1$ and $|\nu_p(n) - \nu_p(N)| \le 1$ for all primes $p$, it is
the product of the primes $p$ with $\nu_p(n) = \nu_p(N) + 1$. -/
def upPart (N n : ℕ) : ℕ := n / Nat.gcd n N

/-- **The deficient part $n^-$.** For natural numbers $N$, $n$, `downPart N n` is
$N/\gcd(n, N)$; when $N, n \ge 1$ and $|\nu_p(n) - \nu_p(N)| \le 1$ for all primes $p$, it is
the product of the primes $p$ with $\nu_p(n) = \nu_p(N) - 1$. -/
def downPart (N n : ℕ) : ℕ := N / Nat.gcd n N

/-- **Closeness to $N$.** `NearN N n` states that $n \ge 1$ and
$|\nu_p(n) - \nu_p(N)| \le 1$ for every prime $p$. -/
def NearN (N n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → |(n.factorization p : ℤ) - N.factorization p| ≤ 1

/-- If $n \ge 1$, then $n^+ \ge 1$. -/
theorem upPart_pos {N n : ℕ} (hn : 0 < n) : 0 < upPart N n :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n N)) (Nat.gcd_pos_of_pos_left N hn)

/-- If $N \ge 1$, then $n^- \ge 1$. -/
theorem downPart_pos {N n : ℕ} (hN : 0 < N) : 0 < downPart N n :=
  Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_right n N)) (Nat.gcd_pos_of_pos_right n hN)

/-- $n^- \mid N$. -/
theorem downPart_dvd (N n : ℕ) : downPart N n ∣ N :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n N)

/-- $n \cdot n^- = N \cdot n^+$. -/
theorem mul_downPart (N n : ℕ) : n * downPart N n = N * upPart N n := by
  unfold downPart upPart
  rw [← Nat.mul_div_assoc n (Nat.gcd_dvd_right n N), ← Nat.mul_div_assoc N (Nat.gcd_dvd_left n N),
    mul_comm]

/-- If $N \ge 1$ and $n$ is close to $N$, then $n^-$ is squarefree. -/
theorem squarefree_downPart {N n : ℕ} (hN : 0 < N) (h : NearN N n) :
    Squarefree (downPart N n) := by
  rw [Nat.squarefree_iff_factorization_le_one (downPart_pos hN).ne']
  intro p
  unfold downPart
  rw [Nat.factorization_div (Nat.gcd_dvd_right n N), Nat.factorization_gcd h.1.ne' hN.ne']
  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply]
  by_cases hp : p.Prime
  · have := h.2 p hp
    rcases abs_cases ((n.factorization p : ℤ) - N.factorization p) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      · change N.factorization p - min (n.factorization p) (N.factorization p) ≤ 1; omega
  · simp [Nat.factorization_eq_zero_of_not_prime N hp]

/-- A prime $p$ dividing $N$ but not $n^-$ divides $n$. -/
theorem dvd_of_not_dvd_downPart {N n p : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (hpd : ¬ p ∣ downPart N n) : p ∣ n := by
  have hN : N = Nat.gcd n N * downPart N n := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n N)).symm
  rw [hN] at hpN
  rcases (Nat.Prime.dvd_mul hp).1 hpN with h | h
  · exact h.trans (Nat.gcd_dvd_left n N)
  · exact absurd h hpd

/-- The structural identity $\gcd(v, w) N = \gcd(v, N)\gcd(w, N)$, from
$|\nu_p(v) - \nu_p(N)| + |\nu_p(w) - \nu_p(N)| \le 1$. -/
theorem gcd_mul_eq {N v w : ℕ} (hN : 0 < N) (hv : 0 < v) (hw : 0 < w)
    (h : ∀ p : ℕ, p.Prime →
      |(v.factorization p : ℤ) - N.factorization p| +
        |(w.factorization p : ℤ) - N.factorization p| ≤ 1) :
    Nat.gcd v w * N = Nat.gcd v N * Nat.gcd w N := by
  have g1 := Nat.gcd_pos_of_pos_left w hv
  have g2 := Nat.gcd_pos_of_pos_left N hv
  have g3 := Nat.gcd_pos_of_pos_left N hw
  refine Nat.eq_of_factorization_eq (by positivity) (by positivity) fun p ↦ ?_
  rw [Nat.factorization_mul g1.ne' hN.ne', Nat.factorization_mul g2.ne' g3.ne',
    Nat.factorization_gcd hv.ne' hw.ne', Nat.factorization_gcd hv.ne' hN.ne',
    Nat.factorization_gcd hw.ne' hN.ne']
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.inf_apply]
  change min (v.factorization p) (w.factorization p) + N.factorization p =
    min (v.factorization p) (N.factorization p) + min (w.factorization p) (N.factorization p)
  by_cases hp : p.Prime
  · have := h p hp
    rcases abs_cases ((v.factorization p : ℤ) - N.factorization p) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases ((w.factorization p : ℤ) - N.factorization p) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- From the structural identity: $w = \gcd(v, w)\, v^- w^+$. -/
theorem eq_gcd_mul_downPart_mul_upPart {N v w : ℕ} (hv : 0 < v) (hw : 0 < w)
    (hg : Nat.gcd v w * N = Nat.gcd v N * Nat.gcd w N) :
    w = Nat.gcd v w * downPart N v * upPart N w := by
  have g2 := Nat.gcd_pos_of_pos_left N hv
  have g3 := Nat.gcd_pos_of_pos_left N hw
  have e1 : downPart N v * Nat.gcd v N = N := Nat.div_mul_cancel (Nat.gcd_dvd_right v N)
  have e2 : upPart N w * Nat.gcd w N = w := Nat.div_mul_cancel (Nat.gcd_dvd_left w N)
  refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos g2 g3) ?_
  calc w * (Nat.gcd v N * Nat.gcd w N) = w * (Nat.gcd v w * N) := by rw [hg]
    _ = Nat.gcd v w * (downPart N v * Nat.gcd v N) * (upPart N w * Nat.gcd w N) := by
        rw [e1, e2]; ring
    _ = Nat.gcd v w * downPart N v * upPart N w * (Nat.gcd v N * Nat.gcd w N) := by ring

/-- $\mathrm{coreQuot}(v, w) = v^+ v^- w^+ w^-$. -/
theorem coreQuot_eq {N v w : ℕ} (hv : 0 < v) (hw : 0 < w)
    (hg : Nat.gcd v w * N = Nat.gcd v N * Nat.gcd w N) :
    coreQuot v w = upPart N v * downPart N v * upPart N w * downPart N w := by
  have hw' := eq_gcd_mul_downPart_mul_upPart hv hw hg
  have hv' := eq_gcd_mul_downPart_mul_upPart (N := N) hw hv (by rw [Nat.gcd_comm w v, hg, mul_comm])
  rw [Nat.gcd_comm] at hv'
  have g1 := Nat.gcd_pos_of_pos_left w hv
  unfold coreQuot
  refine Nat.div_eq_of_eq_mul_left (by positivity) ?_
  have e : v * w = (Nat.gcd v w * downPart N w * upPart N v) *
      (Nat.gcd v w * downPart N v * upPart N w) := by
    rw [← hv', ← hw']
  rw [e]
  ring

/-- $\mathrm{recipSum}(t, A \cup B) \le \mathrm{recipSum}(t, A) + \mathrm{recipSum}(t, B)$. -/
theorem recipSum_union_le (t : ℝ) (A B : Finset ℕ) :
    recipSum t (A ∪ B) ≤ recipSum t A + recipSum t B := by
  unfold recipSum
  rw [filter_union, ← sum_union_inter]
  have : 0 ≤ ∑ p ∈ A.filter (fun p : ℕ ↦ t ≤ (p : ℝ)) ∩ B.filter (fun p : ℕ ↦ t ≤ (p : ℝ)),
      (1 : ℝ) / p := sum_nonneg fun _ _ ↦ by positivity
  linarith

/-- For $a, b \ne 0$, the prime reciprocal sum of $ab$ is at most the sum of those of $a$
and $b$. -/
theorem recipSum_mul_le (t : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    recipSum t (a * b).primeFactors ≤ recipSum t a.primeFactors + recipSum t b.primeFactors := by
  rw [Nat.primeFactors_mul ha hb]; exact recipSum_union_le t _ _

/-- $L_t(v, w) \le$ the sum of the prime reciprocal sums of $v^+, v^-, w^+, w^-$. -/
theorem primeSumL_le {N v w : ℕ} (hN : 0 < N) (hv : 0 < v) (hw : 0 < w)
    (hg : Nat.gcd v w * N = Nat.gcd v N * Nat.gcd w N) (t : ℝ) :
    primeSumL t v w ≤ recipSum t (upPart N v).primeFactors +
      recipSum t (downPart N v).primeFactors + recipSum t (upPart N w).primeFactors +
      recipSum t (downPart N w).primeFactors := by
  have h1 := (upPart_pos (N := N) hv).ne'
  have h2 := (downPart_pos (n := v) hN).ne'
  have h3 := (upPart_pos (N := N) hw).ne'
  have h4 := (downPart_pos (n := w) hN).ne'
  change recipSum t (coreQuot v w).primeFactors ≤ _
  rw [coreQuot_eq hv hw hg]
  have := recipSum_mul_le t (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
  have := recipSum_mul_le t (mul_ne_zero h1 h2) h3
  have := recipSum_mul_le t h1 h2
  linarith

/-- $\varphi(v)/(v\, v^-) \le \prod_{p \in T} \frac1p \prod_{p \in S \setminus T}(1 - \frac1p)$,
with $S$ the prime factors of $N$ and $T$ those of $v^-$. -/
theorem totient_div_le_primeWeight {N v : ℕ} (hN : 0 < N) (h : NearN N v) :
    (Nat.totient v : ℝ) / (v * downPart N v) ≤
      primeWeight N.primeFactors (downPart N v).primeFactors := by
  have hv := h.1
  have hsq := squarefree_downPart hN h
  set d := downPart N v
  set S := N.primeFactors
  set T := d.primeFactors
  have htot : (Nat.totient v : ℝ) = v * ∏ p ∈ v.primeFactors, (1 - (1 : ℝ) / p) :=
    cast_totient_eq_mul_prod v
  have hd : (∏ p ∈ T, (1 : ℝ) / p) = 1 / d := by
    rw [prod_div_distrib, prod_const_one]
    congr 1
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  have hsub : S \ T ⊆ v.primeFactors := by
    intro p hp
    rw [mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primeFactors]
    exact ⟨hp.1.1, dvd_of_not_dvd_downPart hp.1.1 hp.1.2.1
      fun hpd ↦ hp.2 ⟨hp.1.1, hpd, (downPart_pos hN).ne'⟩, hv.ne'⟩
  have hle : ∏ p ∈ v.primeFactors, (1 - (1 : ℝ) / p) ≤ ∏ p ∈ S \ T, (1 - (1 : ℝ) / p) := by
    refine prod_le_prod_of_subset_of_le_one₀ hsub (fun p hp ↦ ?_) fun p hp _ ↦ ?_
    · have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      rw [sub_nonneg, div_le_one (by linarith)]; exact this
    · have : (0 : ℝ) ≤ 1 / p := by positivity
      linarith
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have hdpos : (0 : ℝ) < d := by exact_mod_cast downPart_pos hN
  rw [htot, primeWeight, hd, mul_comm (1 / (d : ℝ))]
  calc ((v : ℝ) * ∏ p ∈ v.primeFactors, (1 - (1 : ℝ) / p)) / (v * d)
      = (∏ p ∈ v.primeFactors, (1 - (1 : ℝ) / p)) * (1 / d) := by
        field_simp
    _ ≤ (∏ p ∈ S \ T, (1 - (1 : ℝ) / p)) * (1 / d) :=
        mul_le_mul_of_nonneg_right hle (by positivity)

end MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment
