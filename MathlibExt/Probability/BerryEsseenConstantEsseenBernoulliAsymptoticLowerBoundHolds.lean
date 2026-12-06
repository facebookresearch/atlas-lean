/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenConstant
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Distributions.Binomial

/-!
# Esseen's asymptotic lower bound for a two-point law

This file holds the statement `BerryEsseenWanted.esseenBernoulliAsymptoticLowerBound` and proves
it as `BerryEsseenWanted.esseenBernoulliAsymptoticLowerBound_holds`: there is a standardized
two-point law `μ` such that, for every `ε > 0`, the Kolmogorov error of its normalized `n`-fold
sums is at least `(C_E - ε) β₃(μ) / √n` for arbitrarily large `n`, where
`C_E = (√10 + 3) / (6 √(2π))` is `BerryEsseenConstant.esseenConstant`.

The law has mass `p = (4 - √10) / 2` at `(1 - p) / √(p (1 - p))` and mass `1 - p` at
`-p / √(p (1 - p))`, so its normalized sums are affine images of binomial variables. Along
`n = r ^ 6`, at the lattice point `m = ⌈n p⌉`, the binomial distribution function is at least
`1/2 + (1/2 + (m - n p) + (1 - 2 p) / 6) / √(2 π n p (1 - p))` up to `o(n ^ (-1/2))`. The proof
compares `b(m - k)` with `b(m + k)` through the exact product of consecutive ratios and a
second-order expansion of its logarithm for `k ≤ r ^ 4`, evaluates the truncated moments with
Stein's identity for the binomial law, bounds the far tail by the fourth central moment, and
bounds the central masses with Stirling's formula. Comparing with `Φ(x) ≤ 1/2 + x / √(2π)`
removes the offset `m - n p`, and for this `p` the coefficient
`(1/2 + (1 - 2 p) / 6) / (p ^ 2 + (1 - p) ^ 2)` equals `(√10 + 3) / 6`.

Source: catalogue C19a, the asymptotic normalized Bernoulli lower-row clause.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BerryEsseenModel BerryEsseenConstant

namespace BerryEsseenWanted

/-- **Statement of Esseen's asymptotic lower bound for a two-point law.** For a probability
measure $\mu$ on $\mathbb{R}$ and an integer $n \ge 1$, let $F_n$ be the distribution function of
$(X_1 + \dots + X_n)/\sqrt{n}$ for independent random variables $X_1, X_2, \dots$ each with law
$\mu$, let $\Delta_n(\mu) = \sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)|$, where $\Phi$ is the
standard normal distribution function, let $\beta_3(\mu) = \int |x|^3 \, d\mu$, and let
$C_E = (\sqrt{10} + 3)/(6\sqrt{2\pi})$. This is the proposition that there is a probability
measure $\mu$ on $\mathbb{R}$ with mean $0$ and variance $1$ that is concentrated on two distinct
points, such that for every real $\varepsilon > 0$ and every $N \in \mathbb{N}$ there is a positive
integer $n \ge N$ with
$$\Delta_n(\mu) \ge \frac{(C_E - \varepsilon)\,\beta_3(\mu)}{\sqrt{n}}.$$

Source: catalogue C19a, lower-row Bernoulli asymptotic comment. A single
actual standardized two-point law is chosen before epsilon and the sample-size
threshold. Its normalized sums approach the lower coefficient along arbitrarily
large sample sizes; an original Esseen primary comparison remains a source gap. -/
def esseenBernoulliAsymptoticLowerBound : Prop :=
  ∃ μ : Measure ℝ, IsBernoulliLaw μ ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ n : ℕ+, N ≤ n.1 ∧
      (esseenConstant - ε) * thirdMoment μ / Real.sqrt (n.1 : ℝ) ≤ kolmogorovError μ n

open Finset Real
open scoped unitInterval

/-- The binomial probability mass `bpmf p n j = (n choose j) p ^ j (1 - p) ^ (n - j)`. -/
private noncomputable def bpmf (p : ℝ) (n j : ℕ) : ℝ := (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- The binomial mass is nonnegative for `0 ≤ p ≤ 1`. -/
private theorem bpmf_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n j : ℕ) : 0 ≤ bpmf p n j := by
  have : 0 ≤ 1 - p := by linarith
  unfold bpmf; positivity

/-- The binomial mass vanishes beyond `n`. -/
private theorem bpmf_eq_zero {p : ℝ} {n j : ℕ} (h : n < j) : bpmf p n j = 0 := by
  simp [bpmf, Nat.choose_eq_zero_of_lt h]

/-- The binomial masses sum to one. -/
private theorem sum_bpmf (p : ℝ) (n : ℕ) : ∑ j ∈ range (n + 1), bpmf p n j = 1 := by
  have h := (add_pow p (1 - p) n).symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  unfold bpmf; ring

/-- Pointwise form of Stein's identity for the binomial law. -/
private theorem bpmf_stein_pt (p : ℝ) (n i : ℕ) :
    ((i : ℝ) + 1 - (n + 1) * p) * bpmf p (n + 1) (i + 1) =
      (n + 1) * p * (1 - p) * (bpmf p n i - bpmf p n (i + 1)) := by
  rcases lt_trichotomy i n with h | rfl | h
  · obtain ⟨d, rfl⟩ : ∃ d, n = i + 1 + d := ⟨n - (i + 1), by omega⟩
    have h1 := Nat.add_one_mul_choose_eq (i + 1 + d) i
    have h2 := Nat.choose_mul_succ_eq (i + 1 + d) (i + 1)
    have e1 : i + 1 + d + 1 - (i + 1) = d + 1 := by omega
    rw [e1] at h2
    have h1' : (((i + 1 + d : ℕ) : ℝ) + 1) * ((i + 1 + d).choose i : ℝ) =
        ((i + 1 + d + 1).choose (i + 1) : ℝ) * ((i : ℝ) + 1) := by exact_mod_cast h1
    have h2' : ((i + 1 + d).choose (i + 1) : ℝ) * (((i + 1 + d : ℕ) : ℝ) + 1) =
        ((i + 1 + d + 1).choose (i + 1) : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast h2
    simp only [bpmf]
    have e3 : i + 1 + d - i = d + 1 := by omega
    have e4 : i + 1 + d - (i + 1) = d := by omega
    rw [e1, e3, e4]
    push_cast at h1' h2' ⊢
    linear_combination (-(p ^ (i + 1)) * (1 - p) ^ (d + 2)) * h1' +
      (p ^ (i + 2) * (1 - p) ^ (d + 1)) * h2'
  · rw [bpmf_eq_zero (by omega : i < i + 1)]
    simp only [bpmf, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one]
    ring
  · rw [bpmf_eq_zero (by omega : n + 1 < i + 1), bpmf_eq_zero h,
      bpmf_eq_zero (by omega : n < i + 1)]
    ring

/-- Stein's identity for the binomial law: for `S ~ Bin(n + 1, p)` and `S' ~ Bin(n, p)`,
`E[(S - (n + 1) p) f(S)] = (n + 1) p (1 - p) E[f(S' + 1) - f(S')]`. -/
private theorem bpmf_stein (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (n + 2), ((j : ℝ) - (n + 1) * p) * bpmf p (n + 1) j * f j =
      (n + 1) * p * (1 - p) * ∑ i ∈ range (n + 1), bpmf p n i * (f (i + 1) - f i) := by
  have key : ∑ i ∈ range (n + 1), bpmf p n (i + 1) * f (i + 1) + bpmf p n 0 * f 0 =
      ∑ i ∈ range (n + 1), bpmf p n i * f i := by
    rw [← sum_range_succ' (fun i => bpmf p n i * f i), sum_range_succ,
      bpmf_eq_zero (by omega : n < n + 1), zero_mul, add_zero]
  have h0 : bpmf p (n + 1) 0 = (1 - p) * bpmf p n 0 := by simp [bpmf]; ring
  rw [sum_range_succ']
  have hterm : ∀ i ∈ range (n + 1), (((i + 1 : ℕ) : ℝ) - (n + 1) * p) * bpmf p (n + 1) (i + 1) *
      f (i + 1) =
        (n + 1) * p * (1 - p) * (bpmf p n i * f (i + 1) - bpmf p n (i + 1) * f (i + 1)) := by
    intro i _
    have := bpmf_stein_pt p n i
    push_cast
    linear_combination f (i + 1) * this
  rw [sum_congr rfl hterm, ← mul_sum, sum_sub_distrib, h0]
  simp_rw [mul_sub (bpmf p n _)]
  rw [sum_sub_distrib]
  push_cast
  linear_combination (-(n + 1) * p * (1 - p)) * key

/-- The binomial law `Bin(n, p)` has mean `n p`. -/
private theorem bpmf_moment_one (p : ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), ((j : ℝ) - n * p) * bpmf p n j = 0 := by
  rcases n with _ | n
  · simp
  · have := bpmf_stein p n (fun _ => 1)
    simp only [mul_one, sub_self, mul_zero, sum_const_zero] at this
    push_cast
    exact this

/-- The binomial law `Bin(n, p)` has variance `n p (1 - p)`. -/
private theorem bpmf_moment_two (p : ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), ((j : ℝ) - n * p) ^ 2 * bpmf p n j = n * p * (1 - p) := by
  rcases n with _ | n
  · simp
  · have := bpmf_stein p n (fun j => (j : ℝ) - (n + 1) * p)
    beta_reduce at this
    have h2 : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) - (n + 1) * p - ((i : ℝ) - (n + 1) * p) = 1 := by
      intro i; push_cast; ring
    simp only [h2, mul_one, sum_bpmf] at this
    push_cast
    rw [← this]
    exact sum_congr rfl fun j _ => by ring

/-- Tail identity: for `S ~ Bin(n + 1, p)`,
`E[(S - (n + 1) p); S > j₀] = (n + 1) p (1 - p) b_n(j₀)`. -/
private theorem bpmf_tail_id (p : ℝ) (n j0 : ℕ) :
    ∑ j ∈ range (n + 2), ((j : ℝ) - (n + 1) * p) * bpmf p (n + 1) j * (if j0 < j then 1 else 0) =
      (n + 1) * p * (1 - p) * bpmf p n j0 := by
  rw [bpmf_stein]
  congr 1
  have h : ∀ i ∈ range (n + 1), bpmf p n i * ((if j0 < i + 1 then (1 : ℝ) else 0) -
      (if j0 < i then 1 else 0)) = if j0 = i then bpmf p n i else 0 := by
    intro i _
    rcases lt_trichotomy j0 i with h | rfl | h
    · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right (by omega)]; ring
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  rw [sum_congr rfl h, sum_ite_eq]
  split_ifs with hj
  · rfl
  · rw [bpmf_eq_zero (by simp at hj; omega)]

/-- For `S ~ Bin(n + 1, p)`, `E[(S - (n + 1) p)⁺] = (n + 1) p (1 - p) b_n(⌊(n + 1) p⌋)`. -/
private theorem bpmf_posPart {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    ∑ j ∈ range (n + 2), max ((j : ℝ) - (n + 1) * p) 0 * bpmf p (n + 1) j =
      (n + 1) * p * (1 - p) * bpmf p n ⌊(n + 1) * p⌋₊ := by
  rw [← bpmf_tail_id]
  refine sum_congr rfl fun j _ => ?_
  have hc : 0 ≤ ((n : ℝ) + 1) * p := by positivity
  split_ifs with h
  · have : ((n : ℝ) + 1) * p < j := Nat.lt_of_floor_lt h
    rw [max_eq_left (by linarith)]; ring
  · have : (j : ℝ) ≤ (n + 1) * p := by
      have := Nat.floor_le hc
      have : (j : ℝ) ≤ (⌊((n : ℝ) + 1) * p⌋₊ : ℝ) := by exact_mod_cast (not_lt.mp h)
      linarith
    rw [max_eq_right (by linarith)]; ring

/-- Second moment of `Bin(n, p)` about `(n + 1) p`. -/
private theorem bpmf_moment_two_shift {p : ℝ} (n : ℕ) :
    ∑ j ∈ range (n + 1), ((j : ℝ) - (n + 1) * p) ^ 2 * bpmf p n j = n * p * (1 - p) + p ^ 2 := by
  have h1 := bpmf_moment_one p n
  have h2 := bpmf_moment_two p n
  have hs := sum_bpmf p n
  have : ∀ j ∈ range (n + 1), ((j : ℝ) - (n + 1) * p) ^ 2 * bpmf p n j =
      ((j : ℝ) - n * p) ^ 2 * bpmf p n j - 2 * p * (((j : ℝ) - n * p) * bpmf p n j) +
        p ^ 2 * bpmf p n j := fun j _ => by ring
  rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h1, h2, hs]
  ring

/-- Upper bound for the fourth central moment of `Bin(n + 1, p)`. -/
private theorem bpmf_moment_four_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ∑ j ∈ range (n + 2), ((j : ℝ) - (n + 1) * p) ^ 4 * bpmf p (n + 1) j ≤
      (n + 1) * p * (1 - p) * (3 * ((n + 1) * p * (1 - p)) + 1) := by
  have := bpmf_stein p n (fun j => ((j : ℝ) - (n + 1) * p) ^ 3)
  beta_reduce at this
  have e : ∀ j ∈ range (n + 2), ((j : ℝ) - (n + 1) * p) ^ 4 * bpmf p (n + 1) j =
      ((j : ℝ) - (n + 1) * p) * bpmf p (n + 1) j * ((j : ℝ) - (n + 1) * p) ^ 3 :=
    fun j _ => by ring
  rw [sum_congr rfl e, this]
  have hpq : 0 ≤ ((n : ℝ) + 1) * p * (1 - p) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  apply mul_le_mul_of_nonneg_left _ hpq
  have e2 : ∀ i ∈ range (n + 1), bpmf p n i * ((((i + 1 : ℕ) : ℝ) - (n + 1) * p) ^ 3 -
      ((i : ℝ) - (n + 1) * p) ^ 3) = 3 * (((i : ℝ) - (n + 1) * p) ^ 2 * bpmf p n i) +
        3 * (((i : ℝ) - n * p) * bpmf p n i) - 3 * p * bpmf p n i + bpmf p n i := by
    intro i _; push_cast; ring
  rw [sum_congr rfl e2, sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, bpmf_moment_two_shift, bpmf_moment_one, sum_bpmf]
  nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1)]

/-- Upper bound for `E[((S - (n + 2) p)⁺) ^ 3]` when `S ~ Bin(n + 2, p)`. -/
private theorem bpmf_third_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ∑ j ∈ range (n + 3), (max ((j : ℝ) - (n + 2) * p) 0) ^ 3 * bpmf p (n + 2) j ≤
      (n + 2) * p * (1 - p) * (2 * ((n + 1) * p * (1 - p) * bpmf p n ⌊(n + 1) * p⌋₊) + 1) := by
  have := bpmf_stein p (n + 1) (fun j => (max ((j : ℝ) - (n + 2) * p) 0) ^ 2)
  beta_reduce at this
  have e : ∀ j ∈ range (n + 1 + 2), (max ((j : ℝ) - (n + 2) * p) 0) ^ 3 * bpmf p (n + 2) j =
      ((j : ℝ) - ((n + 1 : ℕ) + 1) * p) * bpmf p (n + 1 + 1) j *
        (max ((j : ℝ) - (n + 2) * p) 0) ^ 2 := by
    intro j _
    push_cast
    rcases le_total ((j : ℝ) - (n + 2) * p) 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  rw [show n + 3 = n + 1 + 2 by ring, sum_congr rfl e, this]
  have hpq : 0 ≤ (((n + 1 : ℕ) : ℝ) + 1) * p * (1 - p) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  push_cast at hpq ⊢
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hb := bpmf_nonneg hp0 hp1
  have pt : ∀ i ∈ range (n + 1 + 1), bpmf p (n + 1) i * ((max ((i : ℝ) + 1 - (n + 2) * p) 0) ^ 2 -
      (max ((i : ℝ) - (n + 2) * p) 0) ^ 2) ≤
        2 * (max ((i : ℝ) - ((n : ℕ) + 1) * p) 0 * bpmf p (n + 1) i) + bpmf p (n + 1) i := by
    intro i _
    have hbi := hb (n + 1) i
    have hx : (i : ℝ) - (n + 2) * p ≤ (i : ℝ) - (n + 1) * p := by linarith
    have key : (max ((i : ℝ) + 1 - (n + 2) * p) 0) ^ 2 - (max ((i : ℝ) - (n + 2) * p) 0) ^ 2 ≤
        2 * max ((i : ℝ) - ((n : ℕ) + 1) * p) 0 + 1 := by
      set x := (i : ℝ) - (n + 2) * p with hxdef
      have hx1 : (i : ℝ) + 1 - (n + 2) * p = x + 1 := by rw [hxdef]; ring
      rw [hx1]
      have hm : x ≤ max ((i : ℝ) - ((n : ℕ) + 1) * p) 0 := le_trans hx (le_max_left _ _)
      have hm0 : 0 ≤ max ((i : ℝ) - ((n : ℕ) + 1) * p) 0 := le_max_right _ _
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, max_eq_left (by linarith)]; nlinarith
      · rw [max_eq_right h]
        rcases le_total 0 (x + 1) with h' | h'
        · rw [max_eq_left h']; nlinarith
        · rw [max_eq_right h']; nlinarith
    nlinarith
  refine (sum_le_sum pt).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_bpmf, bpmf_posPart hp0 n]

/-- Ratio of consecutive binomial masses. -/
private theorem bpmf_ratio (p : ℝ) {N j : ℕ} (hj : j < N) :
    bpmf p N j * (((N : ℝ) - j) * p) = bpmf p N (j + 1) * (((j : ℝ) + 1) * (1 - p)) := by
  obtain ⟨d, rfl⟩ : ∃ d, N = j + 1 + d := ⟨N - (j + 1), by omega⟩
  have h := Nat.choose_succ_right_eq (j + 1 + d) j
  have e1 : j + 1 + d - j = d + 1 := by omega
  rw [e1] at h
  have h' : ((j + 1 + d).choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
      ((j + 1 + d).choose j : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast h
  simp only [bpmf]
  rw [e1, show j + 1 + d - (j + 1) = d by omega]
  push_cast
  linear_combination (-(p ^ (j + 1)) * (1 - p) ^ (d + 1)) * h'

/-- The ratio `b(j) / b(j + 1) = (j + 1) (1 - p) / ((N - j) p)` of consecutive binomial masses. -/
private noncomputable def bratio (p : ℝ) (N j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * (1 - p) / (((N : ℝ) - j) * p)

/-- A binomial mass is a later binomial mass times the intermediate consecutive ratios. -/
private theorem bpmf_prod {p : ℝ} (hp0 : 0 < p) (N a : ℕ) :
    ∀ l : ℕ, a + l ≤ N → bpmf p N a = bpmf p N (a + l) * ∏ i ∈ range l, bratio p N (a + i) := by
  intro l
  induction l with
  | zero => intro _; simp
  | succ l ih =>
    intro h
    have hj : a + l < N := by omega
    have hr := bpmf_ratio p hj
    have hpos : ((N : ℝ) - ((a + l : ℕ) : ℝ)) * p ≠ 0 := by
      have : ((a + l : ℕ) : ℝ) < N := by exact_mod_cast hj
      have : 0 < ((N : ℝ) - ((a + l : ℕ) : ℝ)) := by linarith
      positivity
    have step : bpmf p N (a + l) = bpmf p N (a + l + 1) * bratio p N (a + l) := by
      push_cast at hpos hr
      simp only [bratio]
      push_cast
      rw [mul_div_assoc', eq_div_iff hpos]
      linear_combination hr
    rw [ih (by omega), step, prod_range_succ, show a + (l + 1) = a + l + 1 by ring]
    ring

/-- Second-order lower bound for `log ((a + t + 1/2) / a) - log ((b - t + 1/2) / b)`. -/
private theorem log_pair_lower {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hta : |t| + 1 / 2 ≤ a / 2)
    (htb : |t| + 1 / 2 ≤ b / 2) :
    (t + 1 / 2) / a + (t - 1 / 2) / b - (t + 1 / 2) ^ 2 / (2 * a ^ 2) +
      (t - 1 / 2) ^ 2 / (2 * b ^ 2)
      - 2 * (|t| + 1 / 2) ^ 3 * (1 / a ^ 3 + 1 / b ^ 3) ≤
      Real.log ((a + t + 1 / 2) / a) - Real.log ((b - t + 1 / 2) / b) := by
  set x := (t + 1 / 2) / a with hx
  set y := (t - 1 / 2) / b with hy
  have hxa : |x| ≤ (|t| + 1 / 2) / a := by
    rw [hx, abs_div, abs_of_pos ha]
    gcongr
    calc |t + 1 / 2| ≤ |t| + |1 / 2| := abs_add_le _ _
      _ = |t| + 1 / 2 := by norm_num
  have hyb : |y| ≤ (|t| + 1 / 2) / b := by
    rw [hy, abs_div, abs_of_pos hb]
    gcongr
    calc |t - 1 / 2| ≤ |t| + |1 / 2| := abs_sub _ _
      _ = |t| + 1 / 2 := by norm_num
  have hx2 : |x| ≤ 1 / 2 := by
    refine hxa.trans ?_
    rw [div_le_iff₀ ha]; linarith
  have hy2 : |y| ≤ 1 / 2 := by
    refine hyb.trans ?_
    rw [div_le_iff₀ hb]; linarith
  have e1 : (a + t + 1 / 2) / a = 1 - (-x) := by rw [hx]; field_simp; ring
  have e2 : (b - t + 1 / 2) / b = 1 - y := by rw [hy]; field_simp; ring
  rw [e1, e2]
  have L1 := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  have L2 := Real.abs_log_sub_add_sum_range_le (x := y) (by linarith) 2
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_one, Nat.cast_zero, Nat.cast_one,
    abs_neg] at L1 L2
  have hb1 : |x| ^ 3 / (1 - |x|) ≤ 2 * |x| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  have hb2 : |y| ^ 3 / (1 - |y|) ≤ 2 * |y| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg y) 3]
  have A1 := (abs_le.mp (L1.trans hb1)).1
  have A2 := (abs_le.mp (L2.trans hb2)).2
  have c1 : |x| ^ 3 ≤ (|t| + 1 / 2) ^ 3 * (1 / a ^ 3) := by
    have := pow_le_pow_left₀ (abs_nonneg x) hxa 3
    rw [div_pow] at this
    linarith [show (|t| + 1 / 2) ^ 3 / a ^ 3 = (|t| + 1 / 2) ^ 3 * (1 / a ^ 3) by ring]
  have c2 : |y| ^ 3 ≤ (|t| + 1 / 2) ^ 3 * (1 / b ^ 3) := by
    have := pow_le_pow_left₀ (abs_nonneg y) hyb 3
    rw [div_pow] at this
    linarith [show (|t| + 1 / 2) ^ 3 / b ^ 3 = (|t| + 1 / 2) ^ 3 * (1 / b ^ 3) by ring]
  have ex : (t + 1 / 2) ^ 2 / (2 * a ^ 2) = x ^ 2 / 2 := by rw [hx]; field_simp
  have ey : (t - 1 / 2) ^ 2 / (2 * b ^ 2) = y ^ 2 / 2 := by rw [hy]; field_simp
  rw [ex, ey]
  have : (-x) ^ 2 = x ^ 2 := by ring
  rw [this] at A1
  nlinarith

/-- Closed form of `∑ i < n, (i + a)`. -/
private theorem sum_range_add_lin (a : ℝ) (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ) + a) = n * a + n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Closed form of `∑ i < n, (i + a) ^ 2`. -/
private theorem sum_range_add_sq (a : ℝ) (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ) + a) ^ 2 =
      n * a ^ 2 + a * n * (n - 1) + n * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Algebraic step of the reflected-ratio bound. -/
private theorem quad_sum_lower {p N δ k : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hN : 0 < N) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hk : 0 ≤ k) :
    (2 * δ + (1 - p) - p) * k / (N * p * (1 - p)) -
        ((1 - p) - p) / 3 * k ^ 3 / (N * p * (1 - p)) ^ 2
        - 3 * k / (N * p * (1 - p)) ^ 2 ≤
      2 * k * (1 / (2 * (N * p)) - 1 / (2 * (N * (1 - p))) - 1 / (8 * (N * p) ^ 2) +
          1 / (8 * (N * (1 - p)) ^ 2)) +
        (1 / (N * p) + 1 / (N * (1 - p)) - 1 / (2 * (N * p) ^ 2) - 1 / (2 * (N * (1 - p)) ^ 2)) *
          (2 * k * δ) +
        (-1 / (2 * (N * p) ^ 2) + 1 / (2 * (N * (1 - p)) ^ 2)) *
          (2 * k * δ ^ 2 + 2 / 3 * k ^ 3 - k / 6) := by
  have hq : 0 < 1 - p := by linarith
  have hv : 0 < N * p * (1 - p) := by positivity
  have key : 2 * k * (1 / (2 * (N * p)) - 1 / (2 * (N * (1 - p))) - 1 / (8 * (N * p) ^ 2) +
          1 / (8 * (N * (1 - p)) ^ 2)) +
        (1 / (N * p) + 1 / (N * (1 - p)) - 1 / (2 * (N * p) ^ 2) - 1 / (2 * (N * (1 - p)) ^ 2)) *
          (2 * k * δ) +
        (-1 / (2 * (N * p) ^ 2) + 1 / (2 * (N * (1 - p)) ^ 2)) *
          (2 * k * δ ^ 2 + 2 / 3 * k ^ 3 - k / 6) =
      (2 * δ + (1 - p) - p) * k / (N * p * (1 - p)) -
        ((1 - p) - p) / 3 * k ^ 3 / (N * p * (1 - p)) ^ 2 +
        (-((1 - p) - p) * k / 4 - k * δ * (p ^ 2 + (1 - p) ^ 2) - ((1 - p) - p) * k * δ ^ 2 +
          ((1 - p) - p) * k / 12) / (N * p * (1 - p)) ^ 2 := by
    have hq' : (1 - p) ≠ 0 := hq.ne'
    field_simp
    ring
  set q := 1 - p with hqdef
  rw [key]
  have hbr : -3 * k ≤ -(q - p) * k / 4 - k * δ * (p ^ 2 + q ^ 2) - (q - p) * k * δ ^ 2 +
      (q - p) * k / 12 := by
    have h1 : q - p ≤ 1 := by linarith
    have h2 : -1 ≤ q - p := by linarith
    have h3 : p ^ 2 + q ^ 2 ≤ 1 := by nlinarith
    have h4 : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hk hδ0, mul_nonneg hk (sq_nonneg δ), mul_nonneg (mul_nonneg hk hδ0)
      (by positivity : (0 : ℝ) ≤ p ^ 2 + q ^ 2)]
  have : -3 * k / (N * p * q) ^ 2 ≤ (-(q - p) * k / 4 - k * δ * (p ^ 2 + q ^ 2) -
      (q - p) * k * δ ^ 2 + (q - p) * k / 12) / (N * p * q) ^ 2 :=
    div_le_div_of_nonneg_right hbr (by positivity)
  rw [neg_mul, neg_div] at this
  linarith

/-- Lower bound for `b(m - k) - b(m + k)` at a lattice point `N p ≤ m < N p + 1`, for
`1 ≤ k ≤ m` with `k + 1 ≤ N p / 2` and `k + 1 ≤ N (1 - p) / 2`, from the exact ratio product and
a second-order expansion of its logarithm. -/
private theorem bpmf_reflect_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N m k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ m)
    (hδ0 : (N : ℝ) * p ≤ m) (hδ1 : (m : ℝ) < N * p + 1)
    (hka : (k : ℝ) + 1 ≤ N * p / 2) (hkb : (k : ℝ) + 1 ≤ N * (1 - p) / 2) :
    bpmf p N (m + k) * ((2 * ((m : ℝ) - N * p) + (1 - p) - p) * k / (N * p * (1 - p)) -
        ((1 - p) - p) / 3 * k ^ 3 / (N * p * (1 - p)) ^ 2 - 3 * k / (N * p * (1 - p)) ^ 2 -
        32 * (1 / p ^ 3 + 1 / (1 - p) ^ 3) * k ^ 4 / N ^ 3) ≤
      bpmf p N (m - k) - bpmf p N (m + k) := by
  have hq : 0 < 1 - p := by linarith
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hNpos : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h] at hka; linarith
    · exact_mod_cast h
  have hmkN : m + k ≤ N := by
    have : (m : ℝ) + k ≤ N := by nlinarith
    exact_mod_cast this
  have hprod := bpmf_prod hp0 N (m - k) (2 * k) (by omega)
  rw [show m - k + 2 * k = m + k by omega] at hprod
  set a : ℝ := N * p with ha
  set b : ℝ := N * (1 - p) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  set δ : ℝ := (m : ℝ) - a with hδ
  -- each factor, written through `a`, `b` and the centred variable
  have hfac : ∀ i ∈ range (2 * k), bratio p N (m - k + i) =
      ((a + ((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2) / a) /
        ((b - ((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2) / b) := by
    intro i hi
    have hi' : i < 2 * k := mem_range.mp hi
    have hc : ((m - k + i : ℕ) : ℝ) = (m : ℝ) - k + i := by
      rw [Nat.cast_add, Nat.cast_sub hkm]
    simp only [bratio]
    rw [hc]
    have hden : (N : ℝ) - ((m : ℝ) - k + i) > 0 := by
      have : ((m - k + i : ℕ) : ℝ) < N := by exact_mod_cast (by omega : m - k + i < N)
      rw [hc] at this; linarith
    have e1 : a + ((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2 = (m : ℝ) - k + i + 1 := by rw [hδ]; ring
    have e2 : b - ((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2 = (N : ℝ) - ((m : ℝ) - k + i) := by
      rw [hδ, hb, ha]; ring
    rw [e1, e2, ha, hb]
    have h1 := hden.ne'
    have h2 := hNpos.ne'
    have h3 := hq.ne'
    have h4 := hp0.ne'
    field_simp
  have hpos : ∀ i ∈ range (2 * k), 0 < (a + ((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2) / a ∧
      0 < (b - ((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2) / b := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ 2 * k := by
      have := mem_range.mp hi
      exact_mod_cast this
    have hδ0' : 0 ≤ δ := by rw [hδ]; linarith
    have hδ1' : δ < 1 := by rw [hδ]; linarith
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    constructor
    · apply div_pos _ ha0; linarith
    · apply div_pos _ hb0; linarith
  have hPpos : 0 < ∏ i ∈ range (2 * k), bratio p N (m - k + i) := by
    apply prod_pos
    intro i hi
    rw [hfac i hi]
    exact div_pos (hpos i hi).1 (hpos i hi).2
  have hlogP : Real.log (∏ i ∈ range (2 * k), bratio p N (m - k + i)) =
      ∑ i ∈ range (2 * k), (Real.log ((a + ((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2) / a) -
        Real.log ((b - ((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2) / b)) := by
    rw [Real.log_prod]
    · refine sum_congr rfl fun i hi => ?_
      rw [hfac i hi, Real.log_div (hpos i hi).1.ne' (hpos i hi).2.ne']
    · intro i hi
      rw [hfac i hi]
      exact (div_pos (hpos i hi).1 (hpos i hi).2).ne'
  -- per-term lower bound
  have hterm : ∀ i ∈ range (2 * k),
      (((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2) / a + (((i : ℝ) + (δ - k + 1 / 2)) - 1 / 2) / b -
        (((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2) ^ 2 / (2 * a ^ 2) +
        (((i : ℝ) + (δ - k + 1 / 2)) - 1 / 2) ^ 2 / (2 * b ^ 2) -
        2 * (8 * (k : ℝ) ^ 3) * (1 / a ^ 3 + 1 / b ^ 3) ≤
      Real.log ((a + ((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2) / a) -
        Real.log ((b - ((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2) / b) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ 2 * k := by
      have := mem_range.mp hi
      exact_mod_cast this
    have hδ0' : 0 ≤ δ := by rw [hδ]; linarith
    have hδ1' : δ < 1 := by rw [hδ]; linarith
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have habs : |(i : ℝ) + (δ - k + 1 / 2)| + 1 / 2 ≤ k + 1 := by
      have : |(i : ℝ) + (δ - k + 1 / 2)| ≤ k + 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have h := log_pair_lower ha0 hb0 (habs.trans (by linarith)) (habs.trans (by linarith))
    have hcube : (|(i : ℝ) + (δ - k + 1 / 2)| + 1 / 2) ^ 3 ≤ 8 * (k : ℝ) ^ 3 := by
      have h0 : 0 ≤ |(i : ℝ) + (δ - k + 1 / 2)| + 1 / 2 := by positivity
      have := pow_le_pow_left₀ h0 (habs.trans (by linarith : (k : ℝ) + 1 ≤ 2 * k)) 3
      linarith [show (2 * (k : ℝ)) ^ 3 = 8 * k ^ 3 by ring]
    have hc0 : 0 ≤ 1 / a ^ 3 + 1 / b ^ 3 := by positivity
    nlinarith
  have hsum := sum_le_sum hterm
  rw [← hlogP] at hsum
  have hbp := bpmf_nonneg hp0.le hp1.le N (m + k)
  have hlogle : Real.log (∏ i ∈ range (2 * k), bratio p N (m - k + i)) ≤
      ∏ i ∈ range (2 * k), bratio p N (m - k + i) - 1 := Real.log_le_sub_one_of_pos hPpos
  -- evaluate the polynomial sum
  have hS : ∑ i ∈ range (2 * k),
      ((((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2) / a + (((i : ℝ) + (δ - k + 1 / 2)) - 1 / 2) / b -
        (((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2) ^ 2 / (2 * a ^ 2) +
        (((i : ℝ) + (δ - k + 1 / 2)) - 1 / 2) ^ 2 / (2 * b ^ 2) -
        2 * (8 * (k : ℝ) ^ 3) * (1 / a ^ 3 + 1 / b ^ 3)) =
      2 * k * (1 / (2 * a) - 1 / (2 * b) - 1 / (8 * a ^ 2) + 1 / (8 * b ^ 2)) +
        (1 / a + 1 / b - 1 / (2 * a ^ 2) - 1 / (2 * b ^ 2)) * (2 * k * δ) +
        (-1 / (2 * a ^ 2) + 1 / (2 * b ^ 2)) * (2 * k * δ ^ 2 + 2 / 3 * k ^ 3 - k / 6) -
        32 * (k : ℝ) ^ 4 * (1 / a ^ 3 + 1 / b ^ 3) := by
    have e : ∀ i ∈ range (2 * k),
        ((((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2) / a + (((i : ℝ) + (δ - k + 1 / 2)) - 1 / 2) / b -
          (((i : ℝ) + (δ - k + 1 / 2)) + 1 / 2) ^ 2 / (2 * a ^ 2) +
          (((i : ℝ) + (δ - k + 1 / 2)) - 1 / 2) ^ 2 / (2 * b ^ 2) -
          2 * (8 * (k : ℝ) ^ 3) * (1 / a ^ 3 + 1 / b ^ 3)) =
        (1 / (2 * a) - 1 / (2 * b) - 1 / (8 * a ^ 2) + 1 / (8 * b ^ 2)
          - 2 * (8 * (k : ℝ) ^ 3) * (1 / a ^ 3 + 1 / b ^ 3)) +
        (1 / a + 1 / b - 1 / (2 * a ^ 2) - 1 / (2 * b ^ 2)) * ((i : ℝ) + (δ - k + 1 / 2)) +
        (-1 / (2 * a ^ 2) + 1 / (2 * b ^ 2)) * ((i : ℝ) + (δ - k + 1 / 2)) ^ 2 := by
      intro i _; field_simp; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_const, card_range, ← mul_sum,
      ← mul_sum, sum_range_add_lin, sum_range_add_sq, nsmul_eq_mul]
    push_cast
    ring
  rw [hS] at hsum
  have hq3 := quad_sum_lower (δ := δ) (k := (k : ℝ)) hp0 hp1 hNpos (by rw [hδ]; linarith)
    (by rw [hδ]; linarith) (by linarith)
  have hcub : 32 * (1 / p ^ 3 + 1 / (1 - p) ^ 3) * (k : ℝ) ^ 4 / N ^ 3 =
      32 * (k : ℝ) ^ 4 * (1 / a ^ 3 + 1 / b ^ 3) := by
    rw [ha, hb]; field_simp
  rw [hprod]
  have : bpmf p N (m + k) * ∏ i ∈ range (2 * k), bratio p N (m - k + i) - bpmf p N (m + k) =
      bpmf p N (m + k) * (∏ i ∈ range (2 * k), bratio p N (m - k + i) - 1) := by ring
  rw [this]
  apply mul_le_mul_of_nonneg_left _ hbp
  rw [hcub]
  simp only [ha, hb] at hsum
  linarith

/-- Stirling form of a binomial mass. -/
private theorem bpmf_stirling (p : ℝ) {k k' : ℕ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    bpmf p (k + k') k = Stirling.stirlingSeq (k + k') /
        (Stirling.stirlingSeq k * Stirling.stirlingSeq k') *
      (√(2 * ((k + k' : ℕ) : ℝ)) / (√(2 * (k : ℝ)) * √(2 * (k' : ℝ)))) *
      ((((k + k' : ℕ) : ℝ) * p / k) ^ k * ((((k + k' : ℕ) : ℝ) * (1 - p) / k') ^ k')) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hk0' : (0 : ℝ) < k' := by exact_mod_cast Nat.pos_of_ne_zero hk'
  have h1 : √(2 * (k : ℝ)) ≠ 0 := by positivity
  have h2 : √(2 * (k' : ℝ)) ≠ 0 := by positivity
  have h3 : √(2 * ((k + k' : ℕ) : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < ((k + k' : ℕ) : ℝ) := by push_cast; linarith
    positivity
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have f1 : ((k + k').factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have f2 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have f3 : (k'.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp only [bpmf, Stirling.stirlingSeq]
  rw [Nat.cast_choose ℝ (by omega : k ≤ k + k'), show k + k' - k = k' by omega]
  have hN : (0 : ℝ) < ((k + k' : ℕ) : ℝ) := by push_cast; linarith
  generalize ((k + k' : ℕ) : ℝ) = N at hN h3 ⊢
  simp only [div_pow, mul_pow]
  have hkk : (k : ℝ) ^ k ≠ 0 := by positivity
  have hkk' : (k' : ℝ) ^ k' ≠ 0 := by positivity
  have hek : Real.exp 1 ^ k ≠ 0 := by positivity
  have hek' : Real.exp 1 ^ k' ≠ 0 := by positivity
  field_simp
  ring

/-- The exponential factor of the Stirling form of a binomial mass is at most one. -/
private theorem stirlingGap_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k k' : ℕ} (hk : k ≠ 0)
    (hk' : k' ≠ 0) :
    (((k + k' : ℕ) : ℝ) * p / k) ^ k * ((((k + k' : ℕ) : ℝ) * (1 - p) / k') ^ k') ≤ 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hk0' : (0 : ℝ) < k' := by exact_mod_cast Nat.pos_of_ne_zero hk'
  have hq : 0 < 1 - p := by linarith
  have hN : ((k + k' : ℕ) : ℝ) = k + k' := by push_cast; ring
  rw [hN]
  have hx : 0 < ((k : ℝ) + k') * p / k := by positivity
  have hy : 0 < ((k : ℝ) + k') * (1 - p) / k' := by positivity
  have hG : 0 < (((k : ℝ) + k') * p / k) ^ k * ((((k : ℝ) + k') * (1 - p) / k') ^ k') := by
    positivity
  rw [← Real.exp_log hG, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow]
  have l1 := Real.log_le_sub_one_of_pos hx
  have l2 := Real.log_le_sub_one_of_pos hy
  have e1 : (k : ℝ) * (((k : ℝ) + k') * p / k - 1) +
      k' * (((k : ℝ) + k') * (1 - p) / k' - 1) = 0 := by
    field_simp; ring
  have : (k : ℝ) * Real.log (((k : ℝ) + k') * p / k) +
      k' * Real.log (((k : ℝ) + k') * (1 - p) / k') ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left l1 hk0.le, mul_le_mul_of_nonneg_left l2 hk0'.le]
  calc Real.exp _ ≤ Real.exp 0 := Real.exp_le_exp.mpr this
    _ = 1 := Real.exp_zero

/-- Quadratic lower bound for the exponential factor of the Stirling form of a binomial mass. -/
private theorem stirlingGap_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k k' : ℕ} (hk : k ≠ 0)
    (hk' : k' ≠ 0) :
    1 - ((k : ℝ) - ((k + k' : ℕ) : ℝ) * p) ^ 2 / (((k + k' : ℕ) : ℝ) * p * (1 - p)) ≤
      (((k + k' : ℕ) : ℝ) * p / k) ^ k * ((((k + k' : ℕ) : ℝ) * (1 - p) / k') ^ k') := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hk0' : (0 : ℝ) < k' := by exact_mod_cast Nat.pos_of_ne_zero hk'
  have hq : 0 < 1 - p := by linarith
  have hN : ((k + k' : ℕ) : ℝ) = k + k' := by push_cast; ring
  rw [hN]
  have hx : 0 < ((k : ℝ) + k') * p / k := by positivity
  have hy : 0 < ((k : ℝ) + k') * (1 - p) / k' := by positivity
  have hG : 0 < (((k : ℝ) + k') * p / k) ^ k * ((((k : ℝ) + k') * (1 - p) / k') ^ k') := by
    positivity
  rw [← Real.exp_log hG, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow]
  have l1 := Real.one_sub_inv_le_log_of_pos hx
  have l2 := Real.one_sub_inv_le_log_of_pos hy
  have e1 : (k : ℝ) * (1 - (((k : ℝ) + k') * p / k)⁻¹) +
      k' * (1 - (((k : ℝ) + k') * (1 - p) / k')⁻¹) =
      -(((k : ℝ) - ((k : ℝ) + k') * p) ^ 2 / (((k : ℝ) + k') * p * (1 - p))) := by
    have : ((k : ℝ) + k') ≠ 0 := by positivity
    field_simp; ring
  have : -(((k : ℝ) - ((k : ℝ) + k') * p) ^ 2 / (((k : ℝ) + k') * p * (1 - p))) ≤
      (k : ℝ) * Real.log (((k : ℝ) + k') * p / k) +
      k' * Real.log (((k : ℝ) + k') * (1 - p) / k') := by
    nlinarith [mul_le_mul_of_nonneg_left l1 hk0.le, mul_le_mul_of_nonneg_left l2 hk0'.le]
  have h2 := Real.add_one_le_exp (-(((k : ℝ) - ((k : ℝ) + k') * p) ^ 2 /
    (((k : ℝ) + k') * p * (1 - p))))
  have h3 := Real.exp_le_exp.mpr this
  linarith

/-- The square-root factor of the Stirling form of a binomial mass. -/
private theorem sqrt_stirling_factor {N k k' : ℝ} (hN : 0 < N) (hk : 0 < k) (hk' : 0 < k') :
    √(2 * N) / (√(2 * k) * √(2 * k')) / √π = √(N / (2 * π * k * k')) := by
  rw [div_div, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * k) (2 * k'),
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * k * (2 * k')) π,
    ← Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * k * (2 * k') * π)]
  congr 1
  field_simp

/-- Local upper bound for a binomial mass from Stirling's formula. -/
private theorem bpmf_upper {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k k' : ℕ} (hk : k ≠ 0)
    (hk' : k' ≠ 0)
    {η : ℝ} (hη : Stirling.stirlingSeq (k + k') ≤ √π * (1 + η)) :
    bpmf p (k + k') k ≤ (1 + η) * √(((k : ℝ) + k') / (2 * π * k * k')) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hk0' : (0 : ℝ) < k' := by exact_mod_cast Nat.pos_of_ne_zero hk'
  have s1 := Stirling.sqrt_pi_le_stirlingSeq hk
  have s2 := Stirling.sqrt_pi_le_stirlingSeq hk'
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hG := stirlingGap_le_one hp0 hp1 hk hk'
  have hG0 : 0 ≤ (((k + k' : ℕ) : ℝ) * p / k) ^ k * ((((k + k' : ℕ) : ℝ) * (1 - p) / k') ^ k') := by
    have hq : 0 < 1 - p := by linarith
    positivity
  rw [bpmf_stirling p hk hk']
  have hNc : ((k + k' : ℕ) : ℝ) = k + k' := by push_cast; ring
  rw [hNc] at hG hG0 ⊢
  have hB : 0 < √(2 * ((k : ℝ) + k')) / (√(2 * (k : ℝ)) * √(2 * (k' : ℝ))) := by positivity
  have hsf := sqrt_stirling_factor (N := (k : ℝ) + k') (by positivity) hk0 hk0'
  have hss : 0 < Stirling.stirlingSeq k * Stirling.stirlingSeq k' :=
    mul_pos (hpi.trans_le s1) (hpi.trans_le s2)
  have h0 : 0 ≤ Stirling.stirlingSeq (k + k') := by
    have := Stirling.sqrt_pi_le_stirlingSeq (n := k + k') (by omega); linarith
  have h1 : 0 ≤ 1 + η := by
    by_contra h; push Not at h
    nlinarith
  have hA : Stirling.stirlingSeq (k + k') / (Stirling.stirlingSeq k * Stirling.stirlingSeq k') ≤
      (1 + η) / √π := by
    rw [div_le_div_iff₀ hss hpi]
    have : √π * √π ≤ Stirling.stirlingSeq k * Stirling.stirlingSeq k' :=
      mul_le_mul s1 s2 hpi.le (hpi.le.trans s1)
    calc Stirling.stirlingSeq (k + k') * √π ≤ √π * (1 + η) * √π := by gcongr
      _ = (1 + η) * (√π * √π) := by ring
      _ ≤ (1 + η) * (Stirling.stirlingSeq k * Stirling.stirlingSeq k') := by gcongr
  have hA0 : 0 ≤ Stirling.stirlingSeq (k + k') /
      (Stirling.stirlingSeq k * Stirling.stirlingSeq k') := div_nonneg h0 hss.le
  calc _ ≤ (1 + η) / √π * (√(2 * ((k : ℝ) + k')) / (√(2 * (k : ℝ)) * √(2 * (k' : ℝ)))) * 1 := by
        gcongr
    _ = (1 + η) * (√(2 * ((k : ℝ) + k')) / (√(2 * (k : ℝ)) * √(2 * (k' : ℝ))) / √π) := by ring
    _ = _ := by rw [hsf]

/-- Local lower bound for a binomial mass from Stirling's formula. -/
private theorem bpmf_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k k' : ℕ} (hk : k ≠ 0)
    (hk' : k' ≠ 0)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : Stirling.stirlingSeq k ≤ √π * (1 + η))
    (hη' : Stirling.stirlingSeq k' ≤ √π * (1 + η)) :
    (1 - ((k : ℝ) - ((k : ℝ) + k') * p) ^ 2 / (((k : ℝ) + k') * p * (1 - p))) / (1 + η) ^ 2 *
      √(((k : ℝ) + k') / (2 * π * k * k')) ≤ bpmf p (k + k') k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hk0' : (0 : ℝ) < k' := by exact_mod_cast Nat.pos_of_ne_zero hk'
  have s1 := Stirling.sqrt_pi_le_stirlingSeq hk
  have s2 := Stirling.sqrt_pi_le_stirlingSeq hk'
  have s3 := Stirling.sqrt_pi_le_stirlingSeq (n := k + k') (by omega)
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hG := stirlingGap_ge hp0 hp1 hk hk'
  rw [bpmf_stirling p hk hk']
  have hNc : ((k + k' : ℕ) : ℝ) = k + k' := by push_cast; ring
  rw [hNc] at hG ⊢
  have hsf := sqrt_stirling_factor (N := (k : ℝ) + k') (by positivity) hk0 hk0'
  have hA : 1 / ((1 + η) ^ 2 * √π) ≤
      Stirling.stirlingSeq (k + k') / (Stirling.stirlingSeq k * Stirling.stirlingSeq k') := by
    have hss : 0 < Stirling.stirlingSeq k * Stirling.stirlingSeq k' := by
      have := hpi.trans_le s1; have := hpi.trans_le s2; positivity
    rw [div_le_div_iff₀ (by positivity) hss]
    have : Stirling.stirlingSeq k * Stirling.stirlingSeq k' ≤ (√π * (1 + η)) * (√π * (1 + η)) :=
      mul_le_mul hη hη' (hpi.le.trans s2) (by positivity)
    have hpp : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
    calc 1 * (Stirling.stirlingSeq k * Stirling.stirlingSeq k') ≤
          (√π * (1 + η)) * (√π * (1 + η)) := by
          linarith
      _ = (1 + η) ^ 2 * √π * √π := by ring
      _ ≤ Stirling.stirlingSeq (k + k') * ((1 + η) ^ 2 * √π) := by nlinarith
  have hB : 0 ≤ √(2 * ((k : ℝ) + k')) / (√(2 * (k : ℝ)) * √(2 * (k' : ℝ))) := by positivity
  have hss : 0 < Stirling.stirlingSeq k * Stirling.stirlingSeq k' :=
    mul_pos (hpi.trans_le s1) (hpi.trans_le s2)
  have hA0 : 0 ≤ Stirling.stirlingSeq (k + k') /
      (Stirling.stirlingSeq k * Stirling.stirlingSeq k') := div_nonneg (hpi.le.trans s3) hss.le
  rcases le_or_gt (1 - ((k : ℝ) - ((k : ℝ) + k') * p) ^ 2 / (((k : ℝ) + k') * p * (1 - p))) 0
    with hneg | hpos
  · have hq : 0 < 1 - p := by linarith
    have : 0 ≤ Stirling.stirlingSeq (k + k') / (Stirling.stirlingSeq k * Stirling.stirlingSeq k') *
        (√(2 * ((k : ℝ) + k')) / (√(2 * (k : ℝ)) * √(2 * (k' : ℝ)))) *
        ((((k : ℝ) + k') * p / k) ^ k * ((((k : ℝ) + k') * (1 - p) / k') ^ k')) := by
      have hG0 : 0 ≤ (((k : ℝ) + k') * p / k) ^ k * ((((k : ℝ) + k') * (1 - p) / k') ^ k') := by
        positivity
      exact mul_nonneg (mul_nonneg hA0 hB) hG0
    refine le_trans ?_ this
    have : 0 ≤ √(((k : ℝ) + k') / (2 * π * k * k')) := Real.sqrt_nonneg _
    have : 0 < (1 + η) ^ 2 := by positivity
    have : (1 - ((k : ℝ) - ((k : ℝ) + k') * p) ^ 2 / (((k : ℝ) + k') * p * (1 - p))) / (1 + η) ^ 2
      ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    nlinarith
  · calc _ = 1 / ((1 + η) ^ 2 * √π) *
          (√(2 * ((k : ℝ) + k')) / (√(2 * (k : ℝ)) * √(2 * (k' : ℝ)))) *
          (1 - ((k : ℝ) - ((k : ℝ) + k') * p) ^ 2 / (((k : ℝ) + k') * p * (1 - p))) := by
          rw [← hsf]; field_simp
      _ ≤ _ := by
          have := mul_nonneg hA0 hB
          gcongr

/-- A sum over a window of nonnegative terms is at most the full sum. -/
private theorem bpmf_subsum_le {b g : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hg : ∀ j, 0 ≤ g j) {a l n : ℕ}
    (h : a + l ≤ n + 1) :
    ∑ k ∈ range l, b (a + k) * g (a + k) ≤ ∑ j ∈ range (n + 1), b j * g j := by
  have e := sum_Ico_eq_sum_range (fun j => b j * g j) a (a + l)
  rw [show a + l - a = l by omega] at e
  rw [← e]
  exact sum_le_sum_of_subset_of_nonneg (fun j hj => by simp at hj ⊢; omega)
    (fun j _ _ => mul_nonneg (hb j) (hg j))

/-- A tail sum is at most a full sum of larger nonnegative terms. -/
private theorem bpmf_tailsum_le {f g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) {a n : ℕ}
    (h : ∀ j ∈ Ico a (n + 1), f j ≤ g j) :
    ∑ j ∈ Ico a (n + 1), f j ≤ ∑ j ∈ range (n + 1), g j :=
  (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg
    (fun j hj => by simp at hj ⊢; omega) (fun j _ _ => hg j))

/-- Relation between the binomial masses at sizes `n` and `n + 1`. -/
private theorem bpmf_pred (p : ℝ) {n m : ℕ} (hm : m ≤ n) :
    bpmf p n m * (((n + 1 : ℕ) : ℝ) * (1 - p)) = bpmf p (n + 1) m * (((n + 1 : ℕ) : ℝ) - m) := by
  have h := Nat.choose_mul_succ_eq n m
  have h' : (n.choose m : ℝ) * ((n : ℝ) + 1) =
      ((n + 1).choose m : ℝ) * (((n + 1 - m : ℕ) : ℝ)) := by
    exact_mod_cast h
  rw [Nat.cast_sub (by omega)] at h'
  simp only [bpmf]
  rw [show n + 1 - m = n - m + 1 by omega, pow_succ]
  push_cast at h' ⊢
  linear_combination (p ^ m * (1 - p) ^ (n - m) * (1 - p)) * h'

/-- Lower bound for the truncated first moment to the right of the lattice point `m`. -/
private theorem bpmf_trunc_first {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n m K : ℕ}
    (hm0 : ((n + 1 : ℕ) : ℝ) * p ≤ m) (hm1 : (m : ℝ) < ((n + 1 : ℕ) : ℝ) * p + 1) (hK1 : 1 ≤ K)
    (hmN : m + K ≤ n + 1) :
    ((n + 1 : ℕ) : ℝ) * p * (1 - p) * bpmf p n m - 1 - ((n + 1 : ℕ) : ℝ) * p * (1 - p) / K ≤
      ∑ k ∈ range K, bpmf p (n + 1) (m + (k + 1)) * ((k : ℝ) + 1) := by
  have hb := bpmf_nonneg hp0.le hp1.le (n + 1)
  have htot := sum_bpmf p (n + 1)
  have hmom2 := bpmf_moment_two p (n + 1)
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have ht := bpmf_tail_id p n m
  push_cast at ht hm0 hm1 hmom2 ⊢
  simp only [show n + 2 = n + 1 + 1 from rfl] at ht
  have hind : ∑ j ∈ range (n + 1 + 1), bpmf p (n + 1) j * (if m < j then (1 : ℝ) else 0) ≤ 1 := by
    exact (sum_le_sum fun j _ => mul_le_of_le_one_right (hb j) (by split_ifs <;> norm_num)).trans
      htot.le
  have hind0 : 0 ≤ ∑ j ∈ range (n + 1 + 1), bpmf p (n + 1) j * (if m < j then (1 : ℝ) else 0) :=
    sum_nonneg fun j _ => mul_nonneg (hb j) (by split_ifs <;> norm_num)
  have hS : ∑ j ∈ range (n + 1 + 1),
      bpmf p (n + 1) j * (((j : ℝ) - m) * (if m < j then (1 : ℝ) else 0)) =
      ((n : ℝ) + 1) * p * (1 - p) * bpmf p n m - ((m : ℝ) - ((n : ℝ) + 1) * p) *
        ∑ j ∈ range (n + 1 + 1), bpmf p (n + 1) j * (if m < j then (1 : ℝ) else 0) := by
    rw [← ht, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hS2 : ∑ j ∈ range (n + 1 + 1),
      bpmf p (n + 1) j * (((j : ℝ) - m) * (if m < j then (1 : ℝ) else 0)) =
      ∑ k ∈ range K, bpmf p (n + 1) (m + (k + 1)) * ((k : ℝ) + 1) +
        ∑ j ∈ Ico (m + K + 1) (n + 1 + 1), bpmf p (n + 1) j * ((j : ℝ) - m) := by
    rw [← sum_range_add_sum_Ico _ (by omega : m + 1 ≤ n + 1 + 1),
      ← sum_Ico_consecutive _ (by omega : m + 1 ≤ m + K + 1) (by omega : m + K + 1 ≤ n + 1 + 1)]
    have z : ∑ j ∈ range (m + 1),
        bpmf p (n + 1) j * (((j : ℝ) - m) * (if m < j then (1 : ℝ) else 0)) = 0 :=
      sum_eq_zero fun j hj => by
        rw [ite_eq_right (by simp at hj; omega)]; ring
    rw [z, zero_add, sum_Ico_eq_sum_range, show m + K + 1 - (m + 1) = K by omega]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      rw [ite_eq_left (by omega), show m + 1 + k = m + (k + 1) by ring]
      push_cast; ring
    · refine sum_congr rfl fun j hj => ?_
      rw [ite_eq_left (by simp at hj; omega)]; ring
  have htail : ∑ j ∈ Ico (m + K + 1) (n + 1 + 1), bpmf p (n + 1) j * ((j : ℝ) - m) ≤
      ((n : ℝ) + 1) * p * (1 - p) / K := by
    have h := bpmf_tailsum_le (f := fun j => bpmf p (n + 1) j * ((j : ℝ) - m))
      (g := fun j => ((j : ℝ) - ((n : ℝ) + 1) * p) ^ 2 * bpmf p (n + 1) j / K)
      (fun j => div_nonneg (mul_nonneg (sq_nonneg _) (hb j)) (by linarith))
      (a := m + K + 1) (n := n + 1) (by
        intro j hj
        have hj' : m + K + 1 ≤ j := (mem_Ico.mp hj).1
        have hjr : (m : ℝ) + K + 1 ≤ j := by exact_mod_cast hj'
        rw [le_div_iff₀ (by linarith)]
        have h1 : (j : ℝ) - m ≤ (j : ℝ) - ((n : ℝ) + 1) * p := by linarith
        have h2 : (K : ℝ) ≤ (j : ℝ) - m := by linarith
        have h3 : 0 ≤ (j : ℝ) - m := by linarith
        have h4 : (K : ℝ) * ((j : ℝ) - m) ≤ ((j : ℝ) - ((n : ℝ) + 1) * p) ^ 2 := by
          nlinarith [mul_le_mul h2 h1 (by linarith) h3]
        have := mul_le_mul_of_nonneg_left h4 (hb j)
        linarith)
    refine h.trans (le_of_eq ?_)
    rw [← sum_div, hmom2]
  have hδ0 : 0 ≤ (m : ℝ) - ((n : ℝ) + 1) * p := by linarith
  have hδ1 : (m : ℝ) - ((n : ℝ) + 1) * p < 1 := by linarith
  nlinarith

/-- Upper bound for the truncated third moment to the right of the lattice point `m`. -/
private theorem bpmf_trunc_third {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n m K : ℕ}
    (hm0 : ((n + 2 : ℕ) : ℝ) * p ≤ m) (hmN : m + K ≤ n + 2) :
    ∑ k ∈ range K, bpmf p (n + 2) (m + (k + 1)) * ((k : ℝ) + 1) ^ 3 ≤
      ((n + 2 : ℕ) : ℝ) * p * (1 - p) *
        (2 * (((n : ℝ) + 1) * p * (1 - p) * bpmf p n ⌊((n : ℝ) + 1) * p⌋₊) + 1) := by
  have hb := bpmf_nonneg hp0.le hp1.le (n + 2)
  have h3 := bpmf_third_le hp0.le hp1.le n
  push_cast at hm0 ⊢
  have hsub := bpmf_subsum_le (b := bpmf p (n + 2))
    (g := fun j => (max ((j : ℝ) - ((n : ℝ) + 2) * p) 0) ^ 3)
    hb (fun j => pow_nonneg (le_max_right _ _) 3) (a := m + 1) (l := K) (n := n + 2) (by omega)
  rw [show n + 2 + 1 = n + 3 by ring] at hsub
  refine le_trans ?_ (hsub.trans (le_trans (le_of_eq (sum_congr rfl fun j _ => mul_comm _ _)) h3))
  refine sum_le_sum fun k _ => ?_
  rw [show m + (k + 1) = m + 1 + k by ring]
  apply mul_le_mul_of_nonneg_left _ (hb _)
  have : (k : ℝ) + 1 ≤ ((m + 1 + k : ℕ) : ℝ) - ((n : ℝ) + 2) * p := by push_cast; linarith
  have h0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  rw [max_eq_left (by linarith)]
  exact pow_le_pow_left₀ h0 this 3

/-- Upper bound for the remainder terms of the reflected-ratio expansion. -/
private theorem bpmf_trunc_rem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N m K : ℕ} {V C : ℝ}
    (hV : V = (N : ℝ) * p * (1 - p)) (hVpos : 0 < V) (hC0 : 0 ≤ C) (hNpos : (0 : ℝ) < N)
    (hm0 : (N : ℝ) * p ≤ m) (hmN : m + K ≤ N) :
    ∑ k ∈ range K, bpmf p N (m + (k + 1)) * (3 * ((k : ℝ) + 1) / V ^ 2 +
      C * ((k : ℝ) + 1) ^ 4 / N ^ 3) ≤ 3 / V + C * K ^ 2 * V / N ^ 3 := by
  have hb := bpmf_nonneg hp0.le hp1.le N
  have hmom2 := bpmf_moment_two p N
  rw [← hV] at hmom2
  have hcoef : 0 ≤ 3 / V ^ 2 + C * K ^ 2 / N ^ 3 := by positivity
  have hsub := bpmf_subsum_le (b := bpmf p N) (g := fun j => (3 / V ^ 2 + C * K ^ 2 / N ^ 3) *
    ((j : ℝ) - N * p) ^ 2) hb (fun j => mul_nonneg hcoef (sq_nonneg _))
    (a := m + 1) (l := K) (n := N) (by omega)
  have hval : ∑ j ∈ range (N + 1), bpmf p N j * ((3 / V ^ 2 + C * K ^ 2 / N ^ 3) *
      ((j : ℝ) - N * p) ^ 2) = 3 / V + C * K ^ 2 * V / N ^ 3 := by
    have e : ∑ j ∈ range (N + 1), bpmf p N j * ((3 / V ^ 2 + C * K ^ 2 / N ^ 3) *
        ((j : ℝ) - N * p) ^ 2) = (3 / V ^ 2 + C * K ^ 2 / N ^ 3) *
        ∑ j ∈ range (N + 1), ((j : ℝ) - N * p) ^ 2 * bpmf p N j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [e, hmom2]
    field_simp
  refine le_trans ?_ (hsub.trans (le_of_eq hval))
  refine sum_le_sum fun k hk => ?_
  rw [show m + (k + 1) = m + 1 + k by ring]
  apply mul_le_mul_of_nonneg_left _ (hb _)
  have hkK : (k : ℝ) + 1 ≤ K := by
    have := mem_range.mp hk
    exact_mod_cast this
  have hx : (k : ℝ) + 1 ≤ ((m + 1 + k : ℕ) : ℝ) - N * p := by push_cast; linarith
  have h0 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  have hx2 : ((k : ℝ) + 1) ^ 2 ≤ (((m + 1 + k : ℕ) : ℝ) - N * p) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hx 2
  have e1 : 3 * ((k : ℝ) + 1) / V ^ 2 ≤ 3 / V ^ 2 * (((m + 1 + k : ℕ) : ℝ) - N * p) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have e2 : C * ((k : ℝ) + 1) ^ 4 / N ^ 3 ≤ C * K ^ 2 / N ^ 3 *
      (((m + 1 + k : ℕ) : ℝ) - N * p) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    have : ((k : ℝ) + 1) ^ 4 ≤ (K : ℝ) ^ 2 * (((m + 1 + k : ℕ) : ℝ) - N * p) ^ 2 := by
      have hk2 : ((k : ℝ) + 1) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hkK 2
      nlinarith [sq_nonneg ((k : ℝ) + 1)]
    nlinarith
  linarith

/-- Fourth-moment bound for the binomial tail beyond `m + K`. -/
private theorem bpmf_far_tail {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n m K : ℕ} (hK1 : 1 ≤ K)
    (hm0 : ((n + 1 : ℕ) : ℝ) * p ≤ m) :
    ∑ j ∈ Ico (m + K + 1) (n + 1 + 1), bpmf p (n + 1) j ≤
      ((n + 1 : ℕ) : ℝ) * p * (1 - p) * (3 * (((n + 1 : ℕ) : ℝ) * p * (1 - p)) + 1) / K ^ 4 := by
  have hb := bpmf_nonneg hp0.le hp1.le (n + 1)
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have h4 := bpmf_moment_four_le hp0.le hp1.le n
  push_cast at hm0 h4 ⊢
  have h := bpmf_tailsum_le (f := fun j => bpmf p (n + 1) j)
    (g := fun j => ((j : ℝ) - ((n : ℝ) + 1) * p) ^ 4 * bpmf p (n + 1) j / K ^ 4)
    (fun j => div_nonneg (mul_nonneg (by positivity) (hb j)) (by positivity))
    (a := m + K + 1) (n := n + 1) (by
      intro j hj
      have hj' : m + K + 1 ≤ j := (mem_Ico.mp hj).1
      have hjr : (m : ℝ) + K + 1 ≤ j := by exact_mod_cast hj'
      rw [le_div_iff₀ (by positivity)]
      have h1 : (K : ℝ) ≤ (j : ℝ) - ((n : ℝ) + 1) * p := by linarith
      have : (K : ℝ) ^ 4 ≤ ((j : ℝ) - ((n : ℝ) + 1) * p) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
      nlinarith [hb j])
  refine h.trans ?_
  rw [← sum_div]
  exact div_le_div_of_nonneg_right h4 (by positivity)

/-- Second-order lower bound, with explicit error terms, for `2 P(S ≤ m) - 1` when
`S ~ Bin(n₁ + 2, p)`, `0 < p ≤ 1/2`, `(n₁ + 2) p ≤ m < (n₁ + 2) p + 1`, and the cut-off `K`
satisfies `1 ≤ K ≤ m`, `K + 1 ≤ (n₁ + 2) p / 2` and `K + 1 ≤ (n₁ + 2) (1 - p) / 2`. -/
private theorem bpmf_core {p : ℝ} (hp0 : 0 < p) (hph : p ≤ 1 / 2) (n1 m K : ℕ)
    (hm0 : (((n1 + 2 : ℕ) : ℝ)) * p ≤ m) (hm1 : (m : ℝ) < ((n1 + 2 : ℕ) : ℝ) * p + 1)
    (hK1 : 1 ≤ K) (hKm : K ≤ m) (hKa : (K : ℝ) + 1 ≤ ((n1 + 2 : ℕ) : ℝ) * p / 2)
    (hKb : (K : ℝ) + 1 ≤ ((n1 + 2 : ℕ) : ℝ) * (1 - p) / 2) :
    (1 + (2 * ((m : ℝ) - ((n1 + 2 : ℕ) : ℝ) * p) + (1 - p) - p)) * bpmf p (n1 + 2) m
      - 2 * (((1 - p) - p) / 3) * bpmf p n1 ⌊((n1 : ℝ) + 1) * p⌋₊
      - ((2 * ((m : ℝ) - ((n1 + 2 : ℕ) : ℝ) * p) + (1 - p) - p) *
            (1 / (((n1 + 2 : ℕ) : ℝ) * (1 - p)) + 1 / (((n1 + 2 : ℕ) : ℝ) * p * (1 - p)) + 1 / K)
          + ((1 - p) - p) / 3 / (((n1 + 2 : ℕ) : ℝ) * p * (1 - p))
          + 3 / (((n1 + 2 : ℕ) : ℝ) * p * (1 - p))
          + 32 * (1 / p ^ 3 + 1 / (1 - p) ^ 3) * (K : ℝ) ^ 2 *
              (((n1 + 2 : ℕ) : ℝ) * p * (1 - p)) / ((n1 + 2 : ℕ) : ℝ) ^ 3
          + (((n1 + 2 : ℕ) : ℝ) * p * (1 - p)) * (3 * (((n1 + 2 : ℕ) : ℝ) * p * (1 - p)) + 1) /
              (K : ℝ) ^ 4)
      ≤ 2 * ∑ j ∈ range (m + 1), bpmf p (n1 + 2) j - 1 := by
  have hq : 0 < 1 - p := by linarith
  have hp1 : p < 1 := by linarith
  have hb := bpmf_nonneg hp0.le hp1.le (n1 + 2)
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  obtain ⟨nN, hnN⟩ : ∃ x : ℝ, x = ((n1 + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hNp : (4 : ℝ) ≤ nN * p := by rw [hnN]; linarith
  have hNq : (4 : ℝ) ≤ nN * (1 - p) := by rw [hnN]; linarith
  have hNpos : (0 : ℝ) < nN := by
    have : (0 : ℝ) < nN * (1 - p) := by linarith
    exact pos_of_mul_pos_left this hq.le
  have hmN : m + K ≤ n1 + 2 := by
    have : (m : ℝ) + K ≤ ((n1 + 2 : ℕ) : ℝ) := by rw [← hnN]; rw [← hnN] at hm1 hKb; nlinarith
    exact_mod_cast this
  obtain ⟨V, hV⟩ : ∃ x : ℝ, x = nN * p * (1 - p) := ⟨_, rfl⟩
  have hVpos : 0 < V := by rw [hV]; positivity
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = 32 * (1 / p ^ 3 + 1 / (1 - p) ^ 3) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have htot := sum_bpmf p (n1 + 2)
  -- pieces
  have hsplit : ∑ j ∈ range (m + 1), bpmf p (n1 + 2) j +
      ∑ j ∈ Ico (m + 1) (n1 + 2 + 1), bpmf p (n1 + 2) j = 1 := by
    rw [sum_range_add_sum_Ico _ (by omega)]; exact htot
  have hleft : bpmf p (n1 + 2) m + ∑ k ∈ range K, bpmf p (n1 + 2) (m - (k + 1)) ≤
      ∑ j ∈ range (m + 1), bpmf p (n1 + 2) j := by
    have hr := sum_range_reflect (fun j => bpmf p (n1 + 2) j) (m + 1)
    rw [← hr]
    have hsub : ∑ j ∈ range (K + 1), bpmf p (n1 + 2) (m + 1 - 1 - j) ≤
        ∑ j ∈ range (m + 1), bpmf p (n1 + 2) (m + 1 - 1 - j) :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) (fun j _ _ => hb _)
    refine le_trans (le_of_eq ?_) hsub
    rw [sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    ring
  have hright : ∑ j ∈ Ico (m + 1) (n1 + 2 + 1), bpmf p (n1 + 2) j =
      ∑ k ∈ range K, bpmf p (n1 + 2) (m + (k + 1)) +
        ∑ j ∈ Ico (m + K + 1) (n1 + 2 + 1), bpmf p (n1 + 2) j := by
    rw [← sum_Ico_consecutive _ (by omega : m + 1 ≤ m + K + 1) (by omega : m + K + 1 ≤ n1 + 2 + 1),
      sum_Ico_eq_sum_range, show m + K + 1 - (m + 1) = K by omega]
    congr 1
    exact sum_congr rfl fun k _ => by rw [show m + 1 + k = m + (k + 1) by ring]
  have hdiff : ∀ k ∈ range K, bpmf p (n1 + 2) (m + (k + 1)) *
      ((2 * ((m : ℝ) - nN * p) + (1 - p) - p) * ((k : ℝ) + 1) / V -
        ((1 - p) - p) / 3 * ((k : ℝ) + 1) ^ 3 / V ^ 2 - 3 * ((k : ℝ) + 1) / V ^ 2 -
        C * ((k : ℝ) + 1) ^ 4 / nN ^ 3) ≤
      bpmf p (n1 + 2) (m - (k + 1)) - bpmf p (n1 + 2) (m + (k + 1)) := by
    intro k hk
    have hk' := mem_range.mp hk
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hk'
    have := bpmf_reflect_lower hp0 hp1 (N := n1 + 2) (m := m) (k := k + 1) (by omega) (by omega)
      hm0 hm1 (by linarith) (by linarith)
    rw [← hnN, ← hV, ← hC] at this
    push_cast at this
    exact this
  have hM1 := bpmf_trunc_first hp0 hp1 (n := n1 + 1) (m := m) (K := K) hm0 hm1 hK1 hmN
  simp only [show n1 + 1 + 1 = n1 + 2 from rfl] at hM1
  rw [← hnN, ← hV] at hM1
  have hM3 := bpmf_trunc_third hp0 hp1 (n := n1) (m := m) (K := K) hm0 hmN
  rw [← hnN, ← hV] at hM3
  have hMr := bpmf_trunc_rem hp0 hp1 (N := n1 + 2) (m := m) (K := K) (V := V) (C := C)
    (by rw [hV, hnN]) hVpos hC0 (by rw [← hnN]; exact hNpos) hm0 hmN
  rw [← hnN] at hMr
  have hT := bpmf_far_tail hp0 hp1 (n := n1 + 1) (m := m) (K := K) hK1 hm0
  simp only [show n1 + 1 + 1 = n1 + 2 from rfl] at hT
  rw [← hnN, ← hV] at hT
  have hpred := bpmf_pred p (n := n1 + 1) (m := m) (by omega)
  simp only [show n1 + 1 + 1 = n1 + 2 from rfl] at hpred
  rw [← hnN] at hpred
  rw [← hnN] at hm0 hm1
  rw [← hnN, ← hV, ← hC]
  -- abbreviations
  obtain ⟨α, hα⟩ : ∃ x : ℝ, x = 2 * ((m : ℝ) - nN * p) + (1 - p) - p := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ x : ℝ, x = ((1 - p) - p) / 3 := ⟨_, rfl⟩
  rw [← hα, ← hβ] at hdiff ⊢
  have hα0 : 0 ≤ α := by rw [hα]; linarith
  have hβ0 : 0 ≤ β := by rw [hβ]; linarith
  have e4 : (α / V) * (∑ k ∈ range K, bpmf p (n1 + 2) (m + (k + 1)) * ((k : ℝ) + 1)) -
      (β / V ^ 2) * (∑ k ∈ range K, bpmf p (n1 + 2) (m + (k + 1)) * ((k : ℝ) + 1) ^ 3) -
      (∑ k ∈ range K, bpmf p (n1 + 2) (m + (k + 1)) * (3 * ((k : ℝ) + 1) / V ^ 2 +
        C * ((k : ℝ) + 1) ^ 4 / nN ^ 3)) ≤
      (∑ k ∈ range K, bpmf p (n1 + 2) (m - (k + 1))) -
        ∑ k ∈ range K, bpmf p (n1 + 2) (m + (k + 1)) := by
    have h := sum_le_sum hdiff
    rw [sum_sub_distrib] at h
    refine le_trans (le_of_eq ?_) h
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hβ]; ring
  have e6 : (α / V) * (V * bpmf p n1.succ m - 1 - V / K) ≤
      (α / V) * (∑ k ∈ range K, bpmf p (n1 + 2) (m + (k + 1)) * ((k : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hM1 (by positivity)
  have e12 : (α / V) * (V * bpmf p n1.succ m - 1 - V / K) =
      α * bpmf p n1.succ m - α / V - α / K := by
    field_simp
  have e7 : (β / V ^ 2) * (∑ k ∈ range K, bpmf p (n1 + 2) (m + (k + 1)) * ((k : ℝ) + 1) ^ 3) ≤
      (β / V ^ 2) * (V * (2 * (((n1 : ℝ) + 1) * p * (1 - p) *
        bpmf p n1 ⌊((n1 : ℝ) + 1) * p⌋₊) + 1)) :=
    mul_le_mul_of_nonneg_left hM3 (by positivity)
  have hb2 := bpmf_nonneg hp0.le hp1.le n1 ⌊((n1 : ℝ) + 1) * p⌋₊
  have e11 : (β / V ^ 2) * (V * (2 * (((n1 : ℝ) + 1) * p * (1 - p) *
      bpmf p n1 ⌊((n1 : ℝ) + 1) * p⌋₊) + 1)) ≤ 2 * β * bpmf p n1 ⌊((n1 : ℝ) + 1) * p⌋₊ + β / V := by
    have hle : ((n1 : ℝ) + 1) * p * (1 - p) ≤ V := by
      rw [hV, hnN]; push_cast; nlinarith
    have : (β / V ^ 2) * (V * (2 * (((n1 : ℝ) + 1) * p * (1 - p) *
        bpmf p n1 ⌊((n1 : ℝ) + 1) * p⌋₊) + 1)) = 2 * β * bpmf p n1 ⌊((n1 : ℝ) + 1) * p⌋₊ *
          ((((n1 : ℝ) + 1) * p * (1 - p)) / V) + β / V := by
      field_simp
    rw [this]
    have h1 : (((n1 : ℝ) + 1) * p * (1 - p)) / V ≤ 1 := by rw [div_le_one hVpos]; exact hle
    have h2 : 0 ≤ 2 * β * bpmf p n1 ⌊((n1 : ℝ) + 1) * p⌋₊ := by positivity
    have := mul_le_mul_of_nonneg_left h1 h2
    linarith
  have hb0 : bpmf p (n1 + 2) m ≤ 1 :=
    (single_le_sum (fun j _ => hb j) (mem_range.mpr (by omega : m < n1 + 2 + 1))).trans htot.le
  have hb0' := hb m
  have e10 : α * bpmf p (n1 + 2) m - α / (nN * (1 - p)) ≤ α * bpmf p n1.succ m := by
    have hNq0 : 0 < nN * (1 - p) := by positivity
    have hb1 : bpmf p (n1 + 1) m = bpmf p (n1 + 2) m * (nN - m) / (nN * (1 - p)) := by
      rw [eq_div_iff hNq0.ne']; exact hpred
    have hδ0 : 0 ≤ (m : ℝ) - nN * p := by linarith only [hm0]
    have hδ1 : (m : ℝ) - nN * p < 1 := by linarith only [hm1]
    have : α * bpmf p (n1 + 1) m = α * bpmf p (n1 + 2) m -
        α * (bpmf p (n1 + 2) m * ((m : ℝ) - nN * p)) / (nN * (1 - p)) := by
      rw [hb1]; field_simp; ring
    change α * bpmf p (n1 + 2) m - α / (nN * (1 - p)) ≤ α * bpmf p (n1 + 1) m
    rw [this]
    have : α * (bpmf p (n1 + 2) m * ((m : ℝ) - nN * p)) / (nN * (1 - p)) ≤ α / (nN * (1 - p)) := by
      apply div_le_div_of_nonneg_right _ hNq0.le
      have : bpmf p (n1 + 2) m * ((m : ℝ) - nN * p) ≤ 1 :=
        (mul_le_mul hb0 hδ1.le hδ0 zero_le_one).trans_eq (one_mul 1)
      exact mul_le_of_le_one_right hα0 this
    linarith only [this]
  have e1 := hsplit
  rw [hright] at e1
  have eg : α * (1 / (nN * (1 - p)) + 1 / V + 1 / K) = α / (nN * (1 - p)) + α / V + α / K := by
    ring
  have eg2 : (1 + α) * bpmf p (n1 + 2) m = bpmf p (n1 + 2) m + α * bpmf p (n1 + 2) m := by ring
  have step1 : 2 * ∑ j ∈ range (m + 1), bpmf p (n1 + 2) j - 1 ≥
      bpmf p (n1 + 2) m +
      ((α / V) * (∑ k ∈ range K, bpmf p (n1 + 2) (m + (k + 1)) * ((k : ℝ) + 1)) -
      (β / V ^ 2) * (∑ k ∈ range K, bpmf p (n1 + 2) (m + (k + 1)) * ((k : ℝ) + 1) ^ 3) -
      (∑ k ∈ range K, bpmf p (n1 + 2) (m + (k + 1)) * (3 * ((k : ℝ) + 1) / V ^ 2 +
        C * ((k : ℝ) + 1) ^ 4 / nN ^ 3))) -
      ∑ j ∈ Ico (m + K + 1) (n1 + 2 + 1), bpmf p (n1 + 2) j := by
    linarith only [e1, e4, hleft]
  linarith only [step1, e6, e12, e7, e11, e10, hMr, hT, eg, eg2]

/-- Lower bound `b(m) √(2 π v) ≥ 1 - 2 η - 2 / v` for `S ~ Bin(m + k', p)` with variance `v ≥ 2`,
at a lattice point `(m + k') p ≤ m < (m + k') p + 1` with `m, k' ≠ 0`, when the Stirling
sequence at `m` and at `k'` is at most `√π (1 + η)`. -/
private theorem bpmf_center_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {m k' : ℕ} (hm : m ≠ 0)
    (hk' : k' ≠ 0)
    (hm0 : ((m : ℝ) + k') * p ≤ m) (hm1 : (m : ℝ) < ((m : ℝ) + k') * p + 1)
    (hv : 2 ≤ ((m : ℝ) + k') * p * (1 - p)) {η : ℝ} (hη0 : 0 ≤ η)
    (hs1 : Stirling.stirlingSeq m ≤ √π * (1 + η)) (hs2 : Stirling.stirlingSeq k' ≤ √π * (1 + η)) :
    1 - 2 * η - 2 / (((m : ℝ) + k') * p * (1 - p)) ≤
      bpmf p (m + k') m * √(2 * π * (((m : ℝ) + k') * p * (1 - p))) := by
  have hq : 0 < 1 - p := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hkr : (0 : ℝ) < k' := by exact_mod_cast Nat.pos_of_ne_zero hk'
  obtain ⟨n, hn⟩ : ∃ x : ℝ, x = (m : ℝ) + k' := ⟨_, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ x : ℝ, x = n * p * (1 - p) := ⟨_, rfl⟩
  rw [← hn] at hv hm0 hm1 ⊢
  rw [← hvdef] at hv ⊢
  have hnpos : 0 < n := by rw [hn]; linarith
  have hvpos : 0 < v := by linarith
  have hL := bpmf_lower hp0 hp1 hm hk' hη0 hs1 hs2
  rw [← hn, ← hvdef] at hL
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = (m : ℝ) - n * p := ⟨_, rfl⟩
  rw [← hδ] at hL
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hδ1 : δ < 1 := by rw [hδ]; linarith
  have hT : 0 < √(2 * π * v) := Real.sqrt_pos.mpr (by positivity)
  -- the variance comparison
  have hmk : (m : ℝ) * k' / n ≤ v + 1 := by
    have hk'eq : (k' : ℝ) = n * (1 - p) - δ := by rw [hδ, hn]; ring
    have hmeq : (m : ℝ) = n * p + δ := by rw [hδ]; ring
    rw [div_le_iff₀ hnpos, hmeq, hk'eq, hvdef]
    have : 0 ≤ p := hp0.le
    nlinarith [mul_nonneg hδ0 hδ0, mul_nonneg hδ0 hq.le, mul_nonneg hδ0 this]
  have hroot : √(v / (v + 1)) ≤ √(n / (2 * π * m * k')) * √(2 * π * v) := by
    rw [← Real.sqrt_mul (div_nonneg hnpos.le (by positivity))]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by linarith)]
    have h1 : (m : ℝ) * k' ≤ (v + 1) * n := by
      have := hmk; rw [div_le_iff₀ hnpos] at this; linarith
    have e : n / (2 * π * m * k') * (2 * π * v) * (v + 1) = n * v * (v + 1) / (m * k') := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  have hsq : v / (v + 1) ≤ √(v / (v + 1)) := by
    have h0 : 0 ≤ v / (v + 1) := by positivity
    have h1 : v / (v + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc v / (v + 1) = √(v / (v + 1)) * √(v / (v + 1)) := (Real.mul_self_sqrt h0).symm
      _ ≤ √(v / (v + 1)) * 1 := by
          gcongr
          exact Real.sqrt_le_one.mpr h1
      _ = _ := mul_one _
  have hfrac : 1 - 1 / v ≤ v / (v + 1) := by
    rw [show 1 - 1 / v = (v - 1) / v by field_simp, div_le_div_iff₀ hvpos (by linarith)]
    nlinarith
  have hG : 1 - 1 / v ≤ 1 - δ ^ 2 / v := by
    have : δ ^ 2 ≤ 1 := by nlinarith
    have := div_le_div_of_nonneg_right this hvpos.le
    linarith
  have hG0 : 0 ≤ 1 - 1 / v := by
    rw [sub_nonneg, div_le_one hvpos]; linarith
  have hη1 : 1 - 2 * η ≤ 1 / (1 + η) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg η, mul_nonneg hη0 (sq_nonneg η)]
  -- assemble
  have hchain : (1 - 1 / v) * (1 - 1 / v) / (1 + η) ^ 2 ≤ bpmf p (m + k') m * √(2 * π * v) := by
    have hA : 0 ≤ (1 - δ ^ 2 / v) / (1 + η) ^ 2 := by
      apply div_nonneg _ (by positivity); linarith
    calc (1 - 1 / v) * (1 - 1 / v) / (1 + η) ^ 2
        ≤ (1 - δ ^ 2 / v) / (1 + η) ^ 2 * √(v / (v + 1)) := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul hG (hfrac.trans hsq) hG0 (by linarith)
      _ ≤ (1 - δ ^ 2 / v) / (1 + η) ^ 2 * (√(n / (2 * π * m * k')) * √(2 * π * v)) := by
          gcongr
      _ = ((1 - δ ^ 2 / v) / (1 + η) ^ 2 * √(n / (2 * π * m * k'))) * √(2 * π * v) := by ring
      _ ≤ bpmf p (m + k') m * √(2 * π * v) := by gcongr
  have h2v : 0 ≤ 1 - 2 / v := by rw [sub_nonneg, div_le_one hvpos]; linarith
  have : (1 - 2 / v) * (1 - 2 * η) ≤ (1 - 1 / v) * (1 - 1 / v) / (1 + η) ^ 2 := by
    rw [mul_div_assoc]
    have hsq2 : 1 - 2 / v ≤ (1 - 1 / v) * (1 - 1 / v) := by
      have : (1 - 1 / v) * (1 - 1 / v) = 1 - 2 / v + (1 / v) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (1 / v)]
    calc (1 - 2 / v) * (1 - 2 * η) ≤ (1 - 2 / v) * (1 / (1 + η) ^ 2) :=
          mul_le_mul_of_nonneg_left hη1 h2v
      _ ≤ (1 - 1 / v) * (1 - 1 / v) * (1 / (1 + η) ^ 2) :=
          mul_le_mul_of_nonneg_right hsq2 (by positivity)
      _ = _ := by ring
  have hlast : 1 - 2 * η - 2 / v ≤ (1 - 2 / v) * (1 - 2 * η) := by
    have : 0 ≤ 2 / v * (2 * η) := by positivity
    have e : (1 - 2 / v) * (1 - 2 * η) = 1 - 2 * η - 2 / v + 2 / v * (2 * η) := by ring
    rw [e]; linarith
  linarith

/-- Upper bound `b(j) √(2 π v) ≤ (1 + η) (1 + 2 / v)` for `Bin(j + k', p)` with
`v = (j + k' + 2) p (1 - p) ≥ 2`, `j, k' ≠ 0` and `(j + k' + 1) p - 1 < j ≤ (j + k' + 1) p`, when
the Stirling sequence at `j + k'` is at most `√π (1 + η)`. -/
private theorem bpmf_center_upper {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {j k' : ℕ} (hj : j ≠ 0)
    (hk' : k' ≠ 0)
    (hj0 : ((j : ℝ) + k' + 1) * p - 1 < j) (hj1 : (j : ℝ) ≤ ((j : ℝ) + k' + 1) * p)
    (hv : 2 ≤ ((j : ℝ) + k' + 2) * p * (1 - p)) {η : ℝ} (hη0 : 0 ≤ η)
    (hs : Stirling.stirlingSeq (j + k') ≤ √π * (1 + η)) :
    bpmf p (j + k') j * √(2 * π * (((j : ℝ) + k' + 2) * p * (1 - p))) ≤
      (1 + η) * (1 + 2 / (((j : ℝ) + k' + 2) * p * (1 - p))) := by
  have hq : 0 < 1 - p := by linarith
  have hjr : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hkr : (0 : ℝ) < k' := by exact_mod_cast Nat.pos_of_ne_zero hk'
  obtain ⟨v, hvdef⟩ : ∃ x : ℝ, x = ((j : ℝ) + k' + 2) * p * (1 - p) := ⟨_, rfl⟩
  rw [← hvdef] at hv ⊢
  have hvpos : 0 < v := by linarith
  have hU := bpmf_upper hp0 hp1 hj hk' hs
  have hT : 0 < √(2 * π * v) := Real.sqrt_pos.mpr (by positivity)
  -- j * k' / (j + k') ≥ v - 1
  have hk1 : ((j : ℝ) + k' + 1) * (1 - p) - 1 ≤ k' := by nlinarith
  have hjk : (v - 1) * ((j : ℝ) + k') ≤ (j : ℝ) * k' := by
    have ha : 0 ≤ ((j : ℝ) + k' + 1) * p - 1 := by
      by_contra h; push Not at h
      have : ((j : ℝ) + k' + 1) * (1 - p) - 1 ≤ k' := hk1
      have hv' : v ≤ ((j : ℝ) + k' + 2) * (1 - p) * p := le_of_eq (by rw [hvdef]; ring)
      nlinarith
    have hb : 0 ≤ ((j : ℝ) + k' + 1) * (1 - p) - 1 := by
      by_contra h; push Not at h
      nlinarith
    have hprod : (((j : ℝ) + k' + 1) * p - 1) * (((j : ℝ) + k' + 1) * (1 - p) - 1) ≤ j * k' :=
      mul_le_mul hj0.le hk1 hb hjr.le
    rw [hvdef]
    nlinarith [mul_nonneg hp0.le hq.le]
  have hratio : v / (v - 1) ≤ 1 + 2 / v := by
    rw [div_le_iff₀ (by linarith)]
    have : 1 + 2 / v = (v + 2) / v := by field_simp
    rw [this, div_mul_eq_mul_div, le_div_iff₀ hvpos]
    nlinarith
  have hroot : √(((j : ℝ) + k') / (2 * π * j * k')) * √(2 * π * v) ≤ √(v / (v - 1)) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have e : ((j : ℝ) + k') / (2 * π * j * k') * (2 * π * v) = ((j : ℝ) + k') * v / (j * k') := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have hsq : √(v / (v - 1)) ≤ v / (v - 1) := by
    have h1 : 1 ≤ v / (v - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    calc √(v / (v - 1)) = √(v / (v - 1)) * 1 := (mul_one _).symm
      _ ≤ √(v / (v - 1)) * √(v / (v - 1)) := by
          gcongr
          exact Real.one_le_sqrt.mpr h1
      _ = v / (v - 1) := Real.mul_self_sqrt (by positivity)
  have h1η : 0 ≤ 1 + η := by linarith
  calc bpmf p (j + k') j * √(2 * π * v) ≤
      (1 + η) * √(((j : ℝ) + k') / (2 * π * j * k')) * √(2 * π * v) := by gcongr
    _ = (1 + η) * (√(((j : ℝ) + k') / (2 * π * j * k')) * √(2 * π * v)) := by ring
    _ ≤ (1 + η) * (1 + 2 / v) := by
        gcongr
        exact hroot.trans (hsq.trans hratio)

section
open Set

/-- For `x ≥ 0`, the standard normal distribution function satisfies `Φ(x) ≤ 1/2 + x / √(2π)`. -/
private theorem normalCDF_le_half_add {x : ℝ} (hx : 0 ≤ x) :
    BerryEsseenModel.normalCDF x ≤ 1 / 2 + x / √(2 * π) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  unfold BerryEsseenModel.normalCDF
  rw [cdf_eq_real]
  have hsym : (gaussianReal 0 1).real (Iic 0) = (gaussianReal 0 1).real (Ici 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h
    calc (gaussianReal 0 1).real (Iic 0) = ((gaussianReal 0 1).map (fun x => -x)).real (Iic 0) := by
          rw [h]
      _ = (gaussianReal 0 1).real ((fun x : ℝ => -x) ⁻¹' Iic 0) := by
          rw [map_measureReal_apply measurable_neg measurableSet_Iic]
      _ = _ := by
          congr 1; ext y; simp
  have hcompl : (gaussianReal 0 1).real (Iic 0) + (gaussianReal 0 1).real (Ioi 0) = 1 := by
    rw [← compl_Iic, measureReal_add_measureReal_compl measurableSet_Iic, probReal_univ]
  have hpt : (gaussianReal 0 1).real (Ici 0) = (gaussianReal 0 1).real (Ioi 0) :=
    measureReal_congr Ioi_ae_eq_Ici.symm
  have hhalf : (gaussianReal 0 1).real (Iic 0) = 1 / 2 := by linarith
  have hsplit : (gaussianReal 0 1).real (Iic x) =
      (gaussianReal 0 1).real (Iic 0) + (gaussianReal 0 1).real (Ioc 0 x) := by
    rw [← Iic_union_Ioc_eq_Iic hx]
    exact measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
  have hIoc : (gaussianReal 0 1).real (Ioc 0 x) ≤ x / √(2 * π) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
        (fun y _ => gaussianPDFReal_nonneg 0 1 y))]
    have hle : ∫ y in Ioc 0 x, gaussianPDFReal 0 1 y ≤ ∫ _ in Ioc 0 x, (√(2 * π))⁻¹ := by
      apply setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
        (integrableOn_const (by simp)) measurableSet_Ioc
      intro y _
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one]
      have : Real.exp (-(y - 0) ^ 2 / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (y - 0) ^ 2 := sq_nonneg _
        linarith [div_nonneg this (by norm_num : (0 : ℝ) ≤ 2)]
      have h0 : 0 ≤ (√(2 * π))⁻¹ := by positivity
      calc (√(2 * π))⁻¹ * Real.exp (-(y - 0) ^ 2 / 2) ≤ (√(2 * π))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left this h0
        _ = _ := mul_one _
    refine hle.trans (le_of_eq ?_)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hx, smul_eq_mul]
    ring
  linarith

open scoped Classical in
/-- The number of successes among the first `n` coordinates of an i.i.d. Bernoulli sequence
has the binomial law. -/
private theorem infinitePi_bernoulli_map_card (P : I) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => Ber(True, False, P)).map
      (fun g : ℕ → Prop => ((Finset.range n).filter (fun i => g i)).card) = Bin(n, P) := by
  let h : (↥(Finset.range n) → Prop) → ℕ := fun φ =>
    ((Finset.range n).filter (fun i => if hi : i ∈ Finset.range n then φ ⟨i, hi⟩ else False)).card
  have hfac : (fun g : ℕ → Prop => ((Finset.range n).filter (fun i => g i)).card) =
      h ∘ (Finset.range n).restrict := by
    funext g
    simp only [Function.comp, h]
    congr 1
    exact Finset.filter_congr fun i hi => by simp [hi, Finset.restrict]
  have hmh : Measurable h := Measurable.of_discrete
  have hmr : Measurable (fun g : ℕ → Prop => (Finset.range n).restrict g) :=
    Finset.measurable_restrict _
  rw [hfac, ← Measure.map_map hmh hmr, Measure.infinitePi_map_restrict]
  have hB : Bin(n, P) = (setBer(Set.Iio n, P)).map Set.ncard := rfl
  have hset : Measurable (fun g : ℕ → Prop => {i | g i}) := MeasurableEquiv.setOfPred.measurable
  have hnc : Measurable (Set.ncard : Set ℕ → ℕ) := by fun_prop
  rw [hB, setBernoulli_eq_map, Measure.map_map hnc hset]
  have hae : (Set.ncard ∘ fun g : ℕ → Prop => {i | g i}) =ᵐ[Measure.infinitePi
      fun i : ℕ => Ber(i ∈ Set.Iio n, False, P)]
      (fun g : ℕ → Prop => ((Finset.range n).filter (fun i => g i)).card) := by
    have h1 := setBernoulli_ae_subset (u := Set.Iio n) (p := P)
    rw [setBernoulli_eq_map] at h1
    have h2 := ae_of_ae_map hset.aemeasurable h1
    filter_upwards [h2] with g hg
    simp only [Function.comp]
    have : {i | g i} = ↑((Finset.range n).filter (fun i => g i)) := by
      ext i
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
      constructor
      · intro hi; exact ⟨by simpa using hg hi, hi⟩
      · intro hi; exact hi.2
    rw [this, Set.ncard_coe_finset]
  rw [Measure.map_congr hae, hfac, ← Measure.map_map hmh hmr, Measure.infinitePi_map_restrict]
  congr 2
  funext i
  have : ((i : ℕ) ∈ Set.Iio n) = True := eq_true (by simpa using Finset.mem_range.mp i.2)
  rw [this]

/-- The standardized two-point law with mass `P` at `(1 - P) / √(P (1 - P))` and mass `1 - P` at
`-P / √(P (1 - P))`. -/
private noncomputable def twoPointLaw (P : I) : Measure ℝ :=
  Ber((1 - (P : ℝ)) / √((P : ℝ) * (1 - P)), -(P : ℝ) / √((P : ℝ) * (1 - P)), P)

open scoped Classical in
/-- At `x = (m - n P) / (√(P (1 - P)) √n)`, the distribution function of the normalized sum of the
two-point law is the binomial distribution function at `m`. -/
private theorem cdf_normalizedLaw_twoPointLaw (P : I) (hP0 : 0 < (P : ℝ)) (hP1 : (P : ℝ) < 1)
    (n : ℕ+) (m : ℕ) :
    cdf (BerryEsseenModel.normalizedLaw (twoPointLaw P) n)
        (((m : ℝ) - n.1 * P) / (√((P : ℝ) * (1 - P)) * √(n.1 : ℝ))) =
      ∑ j ∈ Finset.range (m + 1), bpmf P n j := by
  set sg := √((P : ℝ) * (1 - P)) with hsg
  have hsg0 : 0 < sg := Real.sqrt_pos.mpr (mul_pos hP0 (by linarith))
  have hn0 : (0 : ℝ) < √(n.1 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast n.pos)
  let f : Prop → ℝ := fun b => if b then (1 - (P : ℝ)) / sg else -(P : ℝ) / sg
  have hf : Measurable f := Measurable.of_discrete
  have hμ : twoPointLaw P = (Ber(True, False, P)).map f := by
    rw [map_bernoulliMeasure' True False hf]
    simp [f, twoPointLaw, hsg]
  let φ : ℕ → ℝ := fun c => ((c : ℝ) - n.1 * P) / (sg * √(n.1 : ℝ))
  have hφ : Measurable φ := Measurable.of_discrete
  let cnt : (ℕ → Prop) → ℕ := fun g => ((Finset.range n).filter (fun i => g i)).card
  have hcnt : Measurable cnt := by
    have e : cnt = (fun φ' : ↥(Finset.range n.1) → Prop =>
        ((Finset.range n).filter
          (fun i => if hi : i ∈ Finset.range n then φ' ⟨i, hi⟩ else False)).card)
          ∘ (Finset.range n).restrict := by
      funext g
      simp only [Function.comp, cnt]
      congr 1
      exact Finset.filter_congr fun i hi => by simp [hi, Finset.restrict]
    rw [e]
    exact Measurable.of_discrete.comp (Finset.measurable_restrict _)
  have hsum : (BerryEsseenModel.normalizedSum n) ∘ (fun g : ℕ → Prop => fun i => f (g i)) =
      φ ∘ cnt := by
    funext g
    simp only [Function.comp, BerryEsseenModel.normalizedSum, φ, cnt]
    have hfi : ∀ i, f (g i) = ((if g i then (1 : ℝ) else 0) - P) / sg := by
      intro i; simp only [f]; split_ifs <;> ring
    simp only [hfi]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp
    rfl
  have hlaw : BerryEsseenModel.normalizedLaw (twoPointLaw P) n = (Bin(n.1, P)).map φ := by
    unfold BerryEsseenModel.normalizedLaw BerryEsseenModel.iidLaw
    rw [hμ, ← Measure.infinitePi_map_pi (μ := fun _ => Ber(True, False, P)) (fun _ => hf),
      Measure.map_map (BerryEsseenModel.normalizedSum_measurable n)
        (show Measurable (fun g : ℕ → Prop => fun i => f (g i)) from
          measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply i)),
      hsum, ← Measure.map_map hφ hcnt, infinitePi_bernoulli_map_card]
    rfl
  rw [hlaw]
  have : IsProbabilityMeasure ((Bin(n.1, P)).map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  rw [cdf_eq_real, map_measureReal_apply hφ measurableSet_Iic]
  have hpre : φ ⁻¹' Iic (((m : ℝ) - n.1 * P) / (sg * √(n.1 : ℝ))) =
      ↑(Finset.range (m + 1)) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_Iic, φ, Finset.coe_range, Set.mem_Iio]
    rw [div_le_div_iff_of_pos_right (by positivity)]
    constructor
    · intro h; have : (c : ℝ) ≤ m := by linarith
      exact Nat.lt_succ_of_le (by exact_mod_cast this)
    · intro h; have : (c : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ h
      linarith
  rw [hpre, ← sum_measureReal_singleton]
  exact Finset.sum_congr rfl fun j _ => by rw [binomial_real_singleton]; rfl

/-- The two-point law is a probability measure. -/
private theorem twoPoint_prob (P : I) : IsProbabilityMeasure (twoPointLaw P) := by
  unfold twoPointLaw; infer_instance

/-- The two-point law has moments of all orders. -/
private theorem twoPoint_memLp (P : I) (q : ENNReal) : MemLp id q (twoPointLaw P) := by
  have := twoPoint_prob P
  have hbound : ∀ᵐ x ∂(twoPointLaw P),
      ‖x‖ ≤ max ‖(1 - (P : ℝ)) / √((P : ℝ) * (1 - P))‖ ‖-(P : ℝ) / √((P : ℝ) * (1 - P))‖ := by
    rw [twoPointLaw, bernoulliMeasure_def, ae_add_measure_iff]
    refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
    · rw [ae_dirac_iff (measurableSet_le measurable_norm measurable_const)]
      exact le_max_left _ _
    · rw [ae_dirac_iff (measurableSet_le measurable_norm measurable_const)]
      exact le_max_right _ _
  exact MemLp.of_bound measurable_id.aestronglyMeasurable _ hbound

/-- Integrals against the two-point law. -/
private theorem twoPoint_integral (P : I) (f : ℝ → ℝ) :
    (∫ x, f x ∂(twoPointLaw P)) = (P : ℝ) * f ((1 - (P : ℝ)) / √((P : ℝ) * (1 - P))) +
      (1 - (P : ℝ)) * f (-(P : ℝ) / √((P : ℝ) * (1 - P))) := by
  rw [twoPointLaw, integral_bernoulliMeasure]
  simp [smul_eq_mul]

/-- The two-point law is a standardized two-point law. -/
private theorem twoPoint_isBernoulli (P : I) (hP0 : 0 < (P : ℝ)) (hP1 : (P : ℝ) < 1) :
    BerryEsseenConstant.IsBernoulliLaw (twoPointLaw P) := by
  have hq : 0 < 1 - (P : ℝ) := by linarith
  have hs : 0 < √((P : ℝ) * (1 - P)) := Real.sqrt_pos.mpr (mul_pos hP0 hq)
  have hs2 : √((P : ℝ) * (1 - P)) ^ 2 = (P : ℝ) * (1 - P) := Real.sq_sqrt (by positivity)
  have hmean : (P : ℝ) * ((1 - (P : ℝ)) / √((P : ℝ) * (1 - P))) +
      (1 - (P : ℝ)) * (-(P : ℝ) / √((P : ℝ) * (1 - P))) = 0 := by
    rw [show (P : ℝ) * ((1 - (P : ℝ)) / √((P : ℝ) * (1 - P))) +
      (1 - (P : ℝ)) * (-(P : ℝ) / √((P : ℝ) * (1 - P))) =
        ((P : ℝ) * (1 - P) - (1 - P) * P) / √((P : ℝ) * (1 - P)) by ring]
    simp [mul_comm]
  refine ⟨⟨twoPoint_prob P, ?_, ?_, twoPoint_memLp P 3⟩, ?_⟩
  · rw [twoPoint_integral]
    exact hmean
  · have := twoPoint_prob P
    rw [variance_eq_sub (twoPoint_memLp P 2)]
    simp only [Pi.pow_apply, id_eq]
    rw [twoPoint_integral P (fun x => x ^ 2), twoPoint_integral P (fun x => x), hmean, div_pow,
      div_pow, hs2]
    have hpq : (P : ℝ) * (1 - P) ≠ 0 := by positivity
    field_simp
    ring
  · refine ⟨(1 - (P : ℝ)) / √((P : ℝ) * (1 - P)), -(P : ℝ) / √((P : ℝ) * (1 - P)), ?_, ?_⟩
    · intro h
      have h1 : 0 < (1 - (P : ℝ)) / √((P : ℝ) * (1 - P)) := div_pos hq hs
      have h2 : -(P : ℝ) / √((P : ℝ) * (1 - P)) < 0 := div_neg_of_neg_of_pos (by linarith) hs
      linarith
    · simp [twoPointLaw, bernoulliMeasure_def]

/-- The third absolute moment of the two-point law is `(P ^ 2 + (1 - P) ^ 2) / √(P (1 - P))`. -/
private theorem twoPoint_thirdMoment (P : I) (hP0 : 0 < (P : ℝ)) (hP1 : (P : ℝ) < 1) :
    BerryEsseenModel.thirdMoment (twoPointLaw P) =
      ((P : ℝ) ^ 2 + (1 - P) ^ 2) / √((P : ℝ) * (1 - P)) := by
  have hq : 0 < 1 - (P : ℝ) := by linarith
  have hs : 0 < √((P : ℝ) * (1 - P)) := Real.sqrt_pos.mpr (mul_pos hP0 hq)
  have hs2 : √((P : ℝ) * (1 - P)) ^ 2 = (P : ℝ) * (1 - P) := Real.sq_sqrt (by positivity)
  rw [BerryEsseenModel.thirdMoment, twoPoint_integral]
  rw [abs_of_pos (div_pos hq hs), abs_of_neg (div_neg_of_neg_of_pos (by linarith) hs)]
  field_simp
  rw [hs2]
  ring

end

/-- For `x ≥ 1` and `a ≤ b`, `c / x ^ b ≤ c / x ^ a`. -/
private theorem div_pow_le_div_pow {c x : ℝ} (hc : 0 ≤ c) (hx : 1 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    c / x ^ b ≤ c / x ^ a :=
  div_le_div_of_nonneg_left hc (by positivity) (pow_le_pow_right₀ hx hab)

/-- The error terms of `bpmf_core` with `n = x ^ 6` and `K = x ^ 4` are `O(x⁻⁴)`. -/
private theorem binom_err_bound {p x α : ℝ} (hp0 : 0 < p) (hph : p < 1 / 2) (hx : 1 ≤ x)
    (hα3 : α ≤ 3) :
    α * (1 / (x ^ 6 * (1 - p)) + 1 / (x ^ 6 * p * (1 - p)) + 1 / x ^ 4)
      + ((1 - p) - p) / 3 / (x ^ 6 * p * (1 - p)) + 3 / (x ^ 6 * p * (1 - p))
      + 32 * (1 / p ^ 3 + 1 / (1 - p) ^ 3) * (x ^ 4) ^ 2 * (x ^ 6 * p * (1 - p)) / (x ^ 6) ^ 3
      + (x ^ 6 * p * (1 - p)) * (3 * (x ^ 6 * p * (1 - p)) + 1) / (x ^ 4) ^ 4 ≤
    (3 * (1 / (1 - p) + 1 / (p * (1 - p)) + 1) + 1 / (p * (1 - p)) + 3 / (p * (1 - p)) +
      32 * (1 / p ^ 3 + 1 / (1 - p) ^ 3) * (p * (1 - p)) + 3 * (p * (1 - p)) ^ 2 +
        p * (1 - p)) / x ^ 4 := by
  have hq : 0 < 1 - p := by linarith
  have hx0 : 0 < x := by linarith
  have hpq : 0 < p * (1 - p) := mul_pos hp0 hq
  have t1 : 1 / (x ^ 6 * (1 - p)) ≤ (1 / (1 - p)) / x ^ 4 := by
    rw [show 1 / (x ^ 6 * (1 - p)) = (1 / (1 - p)) / x ^ 6 by field_simp]
    exact div_pow_le_div_pow (by positivity) hx (by norm_num)
  have t2 : 1 / (x ^ 6 * p * (1 - p)) ≤ (1 / (p * (1 - p))) / x ^ 4 := by
    rw [show 1 / (x ^ 6 * p * (1 - p)) = (1 / (p * (1 - p))) / x ^ 6 by field_simp]
    exact div_pow_le_div_pow (by positivity) hx (by norm_num)
  have t3 : α * (1 / (x ^ 6 * (1 - p)) + 1 / (x ^ 6 * p * (1 - p)) + 1 / x ^ 4) ≤
      3 * (1 / (1 - p) + 1 / (p * (1 - p)) + 1) / x ^ 4 := by
    have hs : 1 / (x ^ 6 * (1 - p)) + 1 / (x ^ 6 * p * (1 - p)) + 1 / x ^ 4 ≤
        (1 / (1 - p) + 1 / (p * (1 - p)) + 1) / x ^ 4 := by
      rw [add_div, add_div]; linarith
    have h0 : 0 ≤ 1 / (x ^ 6 * (1 - p)) + 1 / (x ^ 6 * p * (1 - p)) + 1 / x ^ 4 := by positivity
    calc _ ≤ 3 * (1 / (x ^ 6 * (1 - p)) + 1 / (x ^ 6 * p * (1 - p)) + 1 / x ^ 4) :=
          mul_le_mul_of_nonneg_right hα3 h0
      _ ≤ 3 * ((1 / (1 - p) + 1 / (p * (1 - p)) + 1) / x ^ 4) := by gcongr
      _ = _ := by ring
  have t4 : ((1 - p) - p) / 3 / (x ^ 6 * p * (1 - p)) ≤ (1 / (p * (1 - p))) / x ^ 4 := by
    have : ((1 - p) - p) / 3 / (x ^ 6 * p * (1 - p)) ≤ 1 / (x ^ 6 * p * (1 - p)) := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    linarith
  have t5 : 3 / (x ^ 6 * p * (1 - p)) ≤ (3 / (p * (1 - p))) / x ^ 4 := by
    rw [show 3 / (x ^ 6 * p * (1 - p)) = (3 / (p * (1 - p))) / x ^ 6 by field_simp]
    exact div_pow_le_div_pow (by positivity) hx (by norm_num)
  have t6 : 32 * (1 / p ^ 3 + 1 / (1 - p) ^ 3) * (x ^ 4) ^ 2 * (x ^ 6 * p * (1 - p)) / (x ^ 6) ^ 3 =
      32 * (1 / p ^ 3 + 1 / (1 - p) ^ 3) * (p * (1 - p)) / x ^ 4 := by
    field_simp
  have t7 : (x ^ 6 * p * (1 - p)) * (3 * (x ^ 6 * p * (1 - p)) + 1) / (x ^ 4) ^ 4 ≤
      (3 * (p * (1 - p)) ^ 2 + p * (1 - p)) / x ^ 4 := by
    have e : (x ^ 6 * p * (1 - p)) * (3 * (x ^ 6 * p * (1 - p)) + 1) / (x ^ 4) ^ 4 =
        3 * (p * (1 - p)) ^ 2 / x ^ 4 + p * (1 - p) / x ^ 10 := by
      field_simp
    rw [e, add_div]
    have := div_pow_le_div_pow hpq.le hx (show 4 ≤ 10 by norm_num)
    linarith
  rw [t6]
  have e2 : (3 * (1 / (1 - p) + 1 / (p * (1 - p)) + 1) + 1 / (p * (1 - p)) + 3 / (p * (1 - p)) +
      32 * (1 / p ^ 3 + 1 / (1 - p) ^ 3) * (p * (1 - p)) + 3 * (p * (1 - p)) ^ 2 +
        p * (1 - p)) / x ^ 4 = 3 * (1 / (1 - p) + 1 / (p * (1 - p)) + 1) / x ^ 4 +
      (1 / (p * (1 - p))) / x ^ 4 + (3 / (p * (1 - p))) / x ^ 4 +
      32 * (1 / p ^ 3 + 1 / (1 - p) ^ 3) * (p * (1 - p)) / x ^ 4 +
      (3 * (p * (1 - p)) ^ 2 + p * (1 - p)) / x ^ 4 := by ring
  rw [e2]
  linarith

/-- `√(2 π x ^ 6 p (1 - p)) ≤ 2 x ^ 3`. -/
private theorem sqrt_variance_le {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) :
    √(2 * π * (x ^ 6 * p * (1 - p))) ≤ 2 * x ^ 3 := by
  have hq : 0 < 1 - p := by linarith
  have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have h4 : 2 * π * (x ^ 6 * p * (1 - p)) ≤ (2 * x ^ 3) ^ 2 := by
    have : 2 * π * (p * (1 - p)) ≤ 4 := by nlinarith [Real.pi_le_four, mul_pos hp0 hq]
    have hx6 : 0 ≤ x ^ 6 := by positivity
    nlinarith
  calc √(2 * π * (x ^ 6 * p * (1 - p))) ≤ √((2 * x ^ 3) ^ 2) := Real.sqrt_le_sqrt h4
    _ = 2 * x ^ 3 := Real.sqrt_sq (by positivity)

/-- Scaling an inequality of the shape of `bpmf_core` by a nonnegative factor. -/
private theorem mul_core_le {A b0 c b2 Err S T : ℝ} (h : A * b0 - c * b2 - Err ≤ S) (hT : 0 ≤ T) :
    A * (b0 * T) - c * (b2 * T) - Err * T ≤ S * T :=
  calc A * (b0 * T) - c * (b2 * T) - Err * T = (A * b0 - c * b2 - Err) * T := by ring
    _ ≤ S * T := mul_le_mul_of_nonneg_right h hT

/-- Algebraic combination of the core inequality with the local bounds. -/
private theorem final_algebra_le {d δ η w A0 b0T b2T ErrT S2T : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hw0 : 0 ≤ w)
    (hA : A0 = 1 + (2 * δ + d))
    (hcore : A0 * b0T - 2 * (d / 3) * b2T - ErrT ≤ S2T)
    (hcl : 1 - 2 * η - 2 * w ≤ b0T) (hcu : b2T ≤ (1 + η) * (1 + 2 * w)) :
    1 + d / 3 - 9 * η - 11 * w - ErrT ≤ S2T - 2 * δ := by
  have hA0 : 0 ≤ A0 := by rw [hA]; linarith
  have h1 : A0 * (1 - 2 * η - 2 * w) ≤ A0 * b0T := mul_le_mul_of_nonneg_left hcl hA0
  have h2 : 2 * (d / 3) * b2T ≤ 2 * (d / 3) * ((1 + η) * (1 + 2 * w)) :=
    mul_le_mul_of_nonneg_left hcu (by positivity)
  have h3 : (1 + 2 * δ + d) * (2 * η + 2 * w) ≤ 4 * (2 * η + 2 * w) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h4 : 2 * (d / 3) * (η + 2 * w + 2 * (η * w)) ≤ 2 / 3 * (η + 4 * w) := by
    have : η * w ≤ w := by nlinarith
    have h5 : η + 2 * w + 2 * (η * w) ≤ η + 4 * w := by linarith
    have h6 : 0 ≤ η + 2 * w + 2 * (η * w) := by positivity
    nlinarith
  have hid : A0 * (1 - 2 * η - 2 * w) - 2 * (d / 3) * ((1 + η) * (1 + 2 * w)) - 2 * δ =
      1 + d / 3 - (1 + 2 * δ + d) * (2 * η + 2 * w) - 2 * (d / 3) * (η + 2 * w + 2 * (η * w)) := by
    rw [hA]; ring
  linarith

/-- For `0 < p < 1/2`, `n = r ^ 6`, `m = ⌈n p⌉` and `S ~ Bin(n, p)`, eventually in `r`,
`(P(S ≤ m) - 1/2) √(2 π n p (1 - p)) - (m - n p) ≥ 1/2 + (1 - 2 p) / 6 - ε`. -/
private theorem bpmf_asymp {p : ℝ} (hp0 : 0 < p) (hph : p < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      1 / 2 + ((1 - p) - p) / 6 - ε ≤
        (∑ j ∈ range (⌈((r ^ 6 : ℕ) : ℝ) * p⌉₊ + 1), bpmf p (r ^ 6) j - 1 / 2) *
          √(2 * π * (((r ^ 6 : ℕ) : ℝ) * p * (1 - p))) -
        ((⌈((r ^ 6 : ℕ) : ℝ) * p⌉₊ : ℝ) - ((r ^ 6 : ℕ) : ℝ) * p) := by
  have hq0 : 0 < 1 - p := by linarith
  have hp1 : p < 1 := by linarith
  have hpq0 : 0 < p * (1 - p) := mul_pos hp0 hq0
  obtain ⟨ε', hε'⟩ : ∃ e : ℝ, e = min ε 1 := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; exact lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := by rw [hε']; exact min_le_right _ _
  have hε'ε : ε' ≤ ε := by rw [hε']; exact min_le_left _ _
  obtain ⟨η, hη⟩ : ∃ e : ℝ, e = ε' / 9 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by rw [hη]; linarith
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, ∀ k ≥ N0, Stirling.stirlingSeq k ≤ √π * (1 + η) := by
    have ht := Stirling.tendsto_stirlingSeq_sqrt_pi
    have hlt : √π < √π * (1 + η) := by
      have := Real.sqrt_pos.mpr Real.pi_pos; nlinarith
    obtain ⟨N0, h⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hlt))
    exact ⟨N0, fun k hk => (h k hk).le⟩
  obtain ⟨E, hE⟩ : ∃ e : ℝ, e = 3 * (1 / (1 - p) + 1 / (p * (1 - p)) + 1) + 1 / (p * (1 - p)) +
      3 / (p * (1 - p)) + 32 * (1 / p ^ 3 + 1 / (1 - p) ^ 3) * (p * (1 - p)) +
      3 * (p * (1 - p)) ^ 2 + p * (1 - p) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨B, hB⟩ : ∃ b : ℝ, b = max (max (4 / p) (((N0 : ℝ) + 2) / p))
      (max ((N0 : ℝ) + 2) ((2 * E + 11 / (p * (1 - p))) / ε')) := ⟨_, rfl⟩
  refine ⟨⌈B⌉₊ + 1, fun r hr => ?_⟩
  obtain ⟨x, hx⟩ : ∃ y : ℝ, y = (r : ℝ) := ⟨_, rfl⟩
  have hxB : B < x := by
    have h1 := Nat.le_ceil B
    have h2 : ((⌈B⌉₊ + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hr
    push_cast at h2
    rw [hx]; linarith
  have hx1 : 4 / p ≤ x := by
    refine le_trans ?_ hxB.le; rw [hB]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hx2 : ((N0 : ℝ) + 2) / p ≤ x := by
    refine le_trans ?_ hxB.le; rw [hB]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hx3 : (N0 : ℝ) + 2 ≤ x := by
    refine le_trans ?_ hxB.le; rw [hB]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hx4 : (2 * E + 11 / (p * (1 - p))) / ε' ≤ x := by
    refine le_trans ?_ hxB.le; rw [hB]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hxp : 4 ≤ x * p := by rw [div_le_iff₀ hp0] at hx1; linarith
  have hxpN : (N0 : ℝ) + 2 ≤ x * p := by rw [div_le_iff₀ hp0] at hx2; linarith
  have hN0r : (0 : ℝ) ≤ N0 := Nat.cast_nonneg N0
  have hxge : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  -- powers of x
  have hx2p : 4 ≤ x ^ 2 * p := by nlinarith
  have hxx6 : x ≤ x ^ 6 := by
    have : 1 ≤ x ^ 5 := one_le_pow₀ (by linarith)
    nlinarith
  have hx46 : 4 * x ^ 4 ≤ x ^ 6 * p := by
    have : x ^ 6 * p = x ^ 4 * (x ^ 2 * p) := by ring
    rw [this]; nlinarith [pow_pos hx0 4]
  have hx46q : 4 * x ^ 4 ≤ x ^ 6 * (1 - p) := by
    have : x ^ 6 * p ≤ x ^ 6 * (1 - p) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hx4ge : 1 ≤ x ^ 4 := one_le_pow₀ (by linarith)
  -- the sample size
  have hr6 : 2 ≤ r ^ 6 := by
    have : (2 : ℝ) ≤ ((r ^ 6 : ℕ) : ℝ) := by push_cast; rw [← hx]; linarith
    exact_mod_cast this
  obtain ⟨n1, hn1⟩ : ∃ n1, r ^ 6 = n1 + 2 := ⟨r ^ 6 - 2, by omega⟩
  have hNx : ((n1 + 2 : ℕ) : ℝ) = x ^ 6 := by rw [← hn1, hx]; push_cast; ring
  have hK : ((r ^ 4 : ℕ) : ℝ) = x ^ 4 := by rw [hx]; push_cast; ring
  rw [hn1]
  obtain ⟨m, hm⟩ : ∃ k : ℕ, k = ⌈((n1 + 2 : ℕ) : ℝ) * p⌉₊ := ⟨_, rfl⟩
  rw [← hm]
  have hm0 : ((n1 + 2 : ℕ) : ℝ) * p ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hm1 : (m : ℝ) < ((n1 + 2 : ℕ) : ℝ) * p + 1 := by
    rw [hm]; exact Nat.ceil_lt_add_one (by positivity)
  -- central lower bound
  have hxp6 : x * p ≤ x ^ 6 * p := mul_le_mul_of_nonneg_right hxx6 hp0.le
  have hpq6 : x ^ 6 * p ≤ x ^ 6 * (1 - p) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hm0x : x ^ 6 * p ≤ m := by rw [← hNx]; exact hm0
  have hm1x : (m : ℝ) < x ^ 6 * p + 1 := by rw [← hNx]; exact hm1
  have hmn : m < n1 + 2 := by
    have : (m : ℝ) < ((n1 + 2 : ℕ) : ℝ) := by
      rw [hNx]; linarith only [hm1x, hx46q, hx4ge]
    exact_mod_cast this
  obtain ⟨k', hk'⟩ : ∃ k, k = n1 + 2 - m := ⟨_, rfl⟩
  have hmk : m + k' = n1 + 2 := by omega
  have hmkr : (m : ℝ) + k' = ((n1 + 2 : ℕ) : ℝ) := by rw [← hmk]; push_cast; ring
  have hm_pos : m ≠ 0 := by
    intro h0; rw [h0] at hm0x; push_cast at hm0x; linarith only [hm0x, hx46, hx4ge]
  have hk'_pos : k' ≠ 0 := by omega
  have hmN0 : N0 ≤ m := by
    have : (N0 : ℝ) ≤ m := by linarith only [hxpN, hxp6, hm0x]
    exact_mod_cast this
  have hk'N0 : N0 ≤ k' := by
    have : (N0 : ℝ) ≤ k' := by
      have h1 : (k' : ℝ) = x ^ 6 - m := by rw [← hNx, ← hmkr]; ring
      rw [h1]
      have : x ^ 6 = x ^ 6 * p + x ^ 6 * (1 - p) := by ring
      linarith only [hm1x, hpq6, hxpN, hxp6, this]
    exact_mod_cast this
  have hv2 : 2 ≤ ((n1 + 2 : ℕ) : ℝ) * p * (1 - p) := by
    rw [hNx]
    have h1 : x ^ 6 * p * (1 - p) = (x ^ 6 * p) * (1 - p) := by ring
    have h2 : 4 ≤ x ^ 6 * p := by linarith only [hx46, hx4ge]
    have h3 : 4 * (1 - p) ≤ (x ^ 6 * p) * (1 - p) := mul_le_mul_of_nonneg_right h2 hq0.le
    linarith only [h1, h3, hph]
  have hcl := bpmf_center_lower hp0 hp1 hm_pos hk'_pos (by rw [hmkr]; exact hm0)
    (by rw [hmkr]; exact hm1) (by rw [hmkr]; exact hv2) hη0.le (hN0 m hmN0) (hN0 k' hk'N0)
  rw [hmkr, hmk] at hcl
  -- central upper bound
  obtain ⟨j, hj⟩ : ∃ k : ℕ, k = ⌊((n1 : ℝ) + 1) * p⌋₊ := ⟨_, rfl⟩
  have hn1x : (n1 : ℝ) + 2 = x ^ 6 := by rw [← hNx]; push_cast; ring
  have hfl0 : 0 ≤ ((n1 : ℝ) + 1) * p := by positivity
  have hj1 : 1 ≤ j := by
    rw [hj]; apply Nat.le_floor
    have : ((n1 : ℝ) + 1) * p = x ^ 6 * p - p := by rw [← hn1x]; ring
    push_cast; rw [this]; linarith only [hx46, hx4ge, hph]
  have hjle : (j : ℝ) ≤ ((n1 : ℝ) + 1) * p := by rw [hj]; exact Nat.floor_le hfl0
  have hjn : j < n1 := by
    have hn1ge : (2 : ℝ) ≤ n1 := by linarith only [hn1x, hx46, hx4ge, hp1, hpq6]
    have h2 : ((n1 : ℝ) + 1) * p ≤ ((n1 : ℝ) + 1) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hph.le (by positivity)
    have : (j : ℝ) < n1 := by linarith only [hjle, h2, hn1ge]
    exact_mod_cast this
  obtain ⟨k'', hk''⟩ : ∃ k, k = n1 - j := ⟨_, rfl⟩
  have hjk : j + k'' = n1 := by omega
  have hjkr : (j : ℝ) + k'' = n1 := by rw [← hjk]; push_cast; ring
  have hn1N0 : N0 ≤ j + k'' := by
    rw [hjk]
    have : (N0 : ℝ) ≤ n1 := by linarith only [hn1x, hx3, hxx6]
    exact_mod_cast this
  have hfl : ((n1 : ℝ) + 1) * p < j + 1 := by rw [hj]; exact Nat.lt_floor_add_one _
  have hcu := bpmf_center_upper hp0 hp1 (j := j) (k' := k'') (by omega) (by omega)
    (by rw [hjkr]; linarith only [hfl]) (by rw [hjkr]; exact hjle)
    (by rw [hjkr, hn1x]; rw [hNx] at hv2; exact hv2) hη0.le (hN0 _ hn1N0)
  rw [hjkr, hjk, hn1x] at hcu
  -- the core inequality
  have hK1 : 1 ≤ r ^ 4 := by
    have : (1 : ℝ) ≤ ((r ^ 4 : ℕ) : ℝ) := by rw [hK]; exact hx4ge
    exact_mod_cast this
  have hKm : r ^ 4 ≤ m := by
    have h1 : x ^ 6 * p ≤ m := by rw [← hNx]; exact hm0
    have : ((r ^ 4 : ℕ) : ℝ) ≤ m := by rw [hK]; linarith
    exact_mod_cast this
  have hKa : ((r ^ 4 : ℕ) : ℝ) + 1 ≤ ((n1 + 2 : ℕ) : ℝ) * p / 2 := by
    rw [hK, hNx]; linarith
  have hKb : ((r ^ 4 : ℕ) : ℝ) + 1 ≤ ((n1 + 2 : ℕ) : ℝ) * (1 - p) / 2 := by
    rw [hK, hNx]; linarith
  have hcore := bpmf_core hp0 hph.le n1 m (r ^ 4) hm0 hm1 hK1 hKm hKa hKb
  rw [hK, ← hj] at hcore
  -- combine
  rw [hNx] at hcore hcl ⊢
  obtain ⟨T, hT⟩ : ∃ t : ℝ, t = √(2 * π * (x ^ 6 * p * (1 - p))) := ⟨_, rfl⟩
  rw [← hT] at hcl hcu ⊢
  have hT0 : 0 ≤ T := by rw [hT]; exact Real.sqrt_nonneg _
  have hTle : T ≤ 2 * x ^ 3 := by rw [hT]; exact sqrt_variance_le hp0 hp1 hx0.le
  have hmc := mul_core_le hcore hT0
  have hδ0 : 0 ≤ (m : ℝ) - x ^ 6 * p := by linarith only [hm0x]
  have hδ1 : (m : ℝ) - x ^ 6 * p < 1 := by linarith only [hm1x]
  have hvpos : 0 < x ^ 6 * p * (1 - p) := by positivity
  have hw : 2 / (x ^ 6 * p * (1 - p)) = 2 * (1 / (x ^ 6 * p * (1 - p))) := by ring
  rw [hw] at hcl hcu
  have hfa := final_algebra_le (d := (1 - p) - p) (δ := (m : ℝ) - x ^ 6 * p) (η := η)
    (w := 1 / (x ^ 6 * p * (1 - p))) (by linarith) (by linarith) hδ0 hδ1 hη0.le hη1
    (by positivity) (by ring) hmc hcl hcu
  have hα3 : 2 * ((m : ℝ) - x ^ 6 * p) + (1 - p) - p ≤ 3 := by linarith only [hδ1, hp0, hph]
  have herr := binom_err_bound hp0 hph (by linarith : (1 : ℝ) ≤ x) hα3
  rw [← hE] at herr
  have h1 := mul_le_mul_of_nonneg_right herr hT0
  have h2 := mul_le_mul_of_nonneg_left hTle (by positivity : (0 : ℝ) ≤ E / x ^ 4)
  have e2 : E / x ^ 4 * (2 * x ^ 3) = 2 * E / x := by field_simp
  have hwle : 1 / (x ^ 6 * p * (1 - p)) ≤ 1 / (p * (1 - p)) / x := by
    rw [div_div, one_div_le_one_div hvpos (by positivity)]
    have : x * (p * (1 - p)) ≤ x ^ 6 * (p * (1 - p)) := mul_le_mul_of_nonneg_right hxx6 hpq0.le
    linarith only [this]
  have hx4' : 2 * E / x + 11 * (1 / (p * (1 - p)) / x) ≤ ε' := by
    rw [div_le_iff₀ hε'0] at hx4
    have : 2 * E / x + 11 * (1 / (p * (1 - p)) / x) = (2 * E + 11 / (p * (1 - p))) / x := by
      field_simp
    rw [this, div_le_iff₀ hx0]
    linarith only [hx4]
  have e3 : (∑ j ∈ range (m + 1), bpmf p (n1 + 2) j - 1 / 2) * T - ((m : ℝ) - x ^ 6 * p) =
      ((2 * ∑ j ∈ range (m + 1), bpmf p (n1 + 2) j - 1) * T - 2 * ((m : ℝ) - x ^ 6 * p)) / 2 := by
    ring
  rw [e3]
  have h9 : 9 * η = ε' := by rw [hη]; ring
  linarith only [hfa, h1, h2, e2, hwle, hx4', h9, hε'ε]

/-- `3 < √10 < 4`. -/
private theorem sqrt_ten_bounds : 3 < √10 ∧ √10 < 4 := by
  constructor
  · rw [show (3 : ℝ) = √(3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (4 : ℝ) = √(4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Esseen's parameter `(4 - √10) / 2` lies in `[0, 1]`. -/
private theorem esseenP_mem : (4 - √10) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := sqrt_ten_bounds
  constructor <;> linarith

/-- **Esseen's asymptotic lower bound for a two-point law.** For a probability measure $\mu$ on
$\mathbb{R}$ and an integer $n \ge 1$, let $F_n$ be the distribution function of
$(X_1 + \dots + X_n)/\sqrt{n}$ for independent random variables $X_1, X_2, \dots$ each with law
$\mu$, let $\Delta_n(\mu) = \sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)|$, where $\Phi$ is the
standard normal distribution function, let $\beta_3(\mu) = \int |x|^3 \, d\mu$, and let
$C_E = (\sqrt{10} + 3)/(6\sqrt{2\pi})$. There is a probability measure $\mu$ on $\mathbb{R}$ with
mean $0$ and variance $1$ that is concentrated on two distinct points, such that for every real
$\varepsilon > 0$ and every $N \in \mathbb{N}$ there is a positive integer $n \ge N$ with
$$\Delta_n(\mu) \ge \frac{(C_E - \varepsilon)\,\beta_3(\mu)}{\sqrt{n}}.$$

In other words, $\limsup_{n \to \infty} \sqrt{n}\,\Delta_n(\mu) / \beta_3(\mu) \ge C_E$.

Source: catalogue C19a, the asymptotic normalized Bernoulli lower-row clause. -/
public theorem esseenBernoulliAsymptoticLowerBound_holds : esseenBernoulliAsymptoticLowerBound := by
  unfold esseenBernoulliAsymptoticLowerBound
  obtain ⟨ht3, ht4⟩ := sqrt_ten_bounds
  set P : I := ⟨(4 - √10) / 2, esseenP_mem⟩ with hPdef
  have hPv : (P : ℝ) = (4 - √10) / 2 := rfl
  have hp0 : 0 < (P : ℝ) := by rw [hPv]; linarith
  have hph : (P : ℝ) < 1 / 2 := by rw [hPv]; linarith
  have hp1 : (P : ℝ) < 1 := by linarith
  refine ⟨twoPointLaw P, twoPoint_isBernoulli P hp0 hp1, fun ε hε N => ?_⟩
  have hq0 : 0 < 1 - (P : ℝ) := by linarith
  have hs0 : 0 < √((P : ℝ) * (1 - P)) := Real.sqrt_pos.mpr (mul_pos hp0 hq0)
  have hsq2 : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨R, hR⟩ := bpmf_asymp hp0 hph
    (ε := ε * ((P : ℝ) ^ 2 + (1 - P) ^ 2) * √(2 * π)) (by positivity)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = max R (max N 1) := ⟨_, rfl⟩
  have hrR : R ≤ r := by rw [hr]; exact le_max_left _ _
  have hrN : N ≤ r := by rw [hr]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hr1 : 1 ≤ r := by rw [hr]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hpos : 0 < r ^ 6 := by positivity
  refine ⟨⟨r ^ 6, hpos⟩, hrN.trans (Nat.le_self_pow (by norm_num) r), ?_⟩
  set n : ℕ+ := ⟨r ^ 6, hpos⟩ with hn
  have hn1 : n.1 = r ^ 6 := rfl
  have hb := hR r hrR
  obtain ⟨m, hm⟩ : ∃ k : ℕ, k = ⌈((r ^ 6 : ℕ) : ℝ) * P⌉₊ := ⟨_, rfl⟩
  rw [← hm] at hb
  have hδ0 : 0 ≤ (m : ℝ) - ((r ^ 6 : ℕ) : ℝ) * P := by
    rw [hm]; linarith [Nat.le_ceil (((r ^ 6 : ℕ) : ℝ) * P)]
  have hnr : (0 : ℝ) < ((r ^ 6 : ℕ) : ℝ) := by exact_mod_cast hpos
  have hsn : 0 < √((r ^ 6 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnr
  -- the evaluation point
  have hcdf := cdf_normalizedLaw_twoPointLaw P hp0 hp1 n m
  rw [hn1] at hcdf
  set x0 : ℝ := ((m : ℝ) - ((r ^ 6 : ℕ) : ℝ) * P) / (√((P : ℝ) * (1 - P)) * √((r ^ 6 : ℕ) : ℝ))
    with hx0
  have hx0nn : 0 ≤ x0 := by rw [hx0]; positivity
  have hK := BerryEsseenModel.pointwise_le_kolmogorovError (twoPointLaw P) n x0
  rw [hcdf] at hK
  have hΦ := normalCDF_le_half_add hx0nn
  -- the normalizing factor
  have hT : √(2 * π * (((r ^ 6 : ℕ) : ℝ) * P * (1 - P))) =
      √(2 * π) * (√((P : ℝ) * (1 - P)) * √((r ^ 6 : ℕ) : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  rw [hT] at hb
  set T : ℝ := √(2 * π) * (√((P : ℝ) * (1 - P)) * √((r ^ 6 : ℕ) : ℝ)) with hTdef
  have hT0 : 0 < T := by positivity
  have hxT : x0 / √(2 * π) = ((m : ℝ) - ((r ^ 6 : ℕ) : ℝ) * P) / T := by
    rw [hx0, hTdef]; field_simp
  have hlow : (1 / 2 + ((1 - (P : ℝ)) - P) / 6 - ε * ((P : ℝ) ^ 2 + (1 - P) ^ 2) * √(2 * π)) / T ≤
      ∑ j ∈ Finset.range (m + 1), bpmf P (r ^ 6) j - 1 / 2 -
        ((m : ℝ) - ((r ^ 6 : ℕ) : ℝ) * P) / T := by
    rw [div_le_iff₀ hT0]
    have : (∑ j ∈ Finset.range (m + 1), bpmf P (r ^ 6) j - 1 / 2 -
        ((m : ℝ) - ((r ^ 6 : ℕ) : ℝ) * P) / T) * T =
        (∑ j ∈ Finset.range (m + 1), bpmf P (r ^ 6) j - 1 / 2) * T -
          ((m : ℝ) - ((r ^ 6 : ℕ) : ℝ) * P) := by field_simp
    rw [this]; exact hb
  have hkol : ∑ j ∈ Finset.range (m + 1), bpmf P (r ^ 6) j - 1 / 2 -
      ((m : ℝ) - ((r ^ 6 : ℕ) : ℝ) * P) / T ≤
        BerryEsseenModel.kolmogorovError (twoPointLaw P) n := by
    rw [← hxT]
    calc _ ≤ ∑ j ∈ Finset.range (m + 1), bpmf P (r ^ 6) j - BerryEsseenModel.normalCDF x0 := by
          linarith only [hΦ]
      _ ≤ |∑ j ∈ Finset.range (m + 1), bpmf P (r ^ 6) j - BerryEsseenModel.normalCDF x0| :=
          le_abs_self _
      _ ≤ _ := hK
  -- the constant identity
  have hconst : (BerryEsseenConstant.esseenConstant - ε) *
      BerryEsseenModel.thirdMoment (twoPointLaw P) /
      Real.sqrt (n.1 : ℝ) =
      (1 / 2 + ((1 - (P : ℝ)) - P) / 6 - ε * ((P : ℝ) ^ 2 + (1 - P) ^ 2) * √(2 * π)) / T := by
    rw [twoPoint_thirdMoment P hp0 hp1, hn1, hTdef, BerryEsseenConstant.esseenConstant]
    have ht2 : √10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have key : (√10 + 3) * ((P : ℝ) ^ 2 + (1 - P) ^ 2) = 6 * (1 / 2 + ((1 - (P : ℝ)) - P) / 6) := by
      rw [hPv]; linear_combination ((√10 - 3) / 2) * ht2
    have key' : 1 / 2 + ((1 - (P : ℝ)) - P) / 6 = (√10 + 3) * ((P : ℝ) ^ 2 + (1 - P) ^ 2) / 6 := by
      linarith only [key]
    rw [key']
    field_simp
  rw [hconst]
  exact hlow.trans hkol

end BerryEsseenWanted
