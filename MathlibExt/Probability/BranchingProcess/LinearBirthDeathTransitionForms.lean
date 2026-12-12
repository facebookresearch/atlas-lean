/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransition

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Closed forms of the linear birth–death transition probabilities

In the linear birth–death process with per-capita birth rate $b \ge 0$ and death rate $d \ge 0$,
the probability $p(n \to m, t)$ of passing from $n$ to $m$ individuals in time $t \ge 0$ is the
$n$-fold convolution of Kendall's law from one individual (`transitionProb`), with Kendall's
extinction probability $\alpha = \alpha(t)$ (`extinctionProb`) and geometric ratio
$\beta = \beta(t)$ (`geomRatio`). The same formulas define these for any real $b$, $d$ and $t$,
where the convolved sequence $p_0 = \alpha$, $p_k = (1 - \alpha)(1 - \beta)\beta^{k-1}$
($k \ge 1$) need not be a probability law. This module proves two closed forms of the
convolution for any real $b$, $d$ and $t$, Bailey's sum with the factor $(1 - \alpha - \beta)^j$
and the sum over the number $j$ of surviving families, and writes them with Kendall's explicit
$\alpha(t)$ and $\beta(t)$ when $b \ne d$.

## Main results

* `transitionProb_eq_sum_choose_mul_choose`: for $n \ge 1$ and every $m$,
  $p(n \to m, t) = \sum_{j=0}^{\min(m,n)} \binom{n}{j}\binom{n+m-j-1}{n-1}
  \alpha^{n-j}\beta^{m-j}(1-\alpha-\beta)^j$.
* `transitionProb_eq_sum_choose_mul_survivors`: for every $n$ and $m \ge 1$,
  $p(n \to m, t) = \sum_{j=1}^{\min(n,m)} \binom{m-1}{j-1}\binom{n}{j}
  \alpha^{n-j}\beta^{m-j}(1-\alpha)^j(1-\beta)^j$.
* `transitionProb_eq_of_ne`: both forms for $b \ne d$ and $n, m \ge 1$, with
  $\alpha = d(e^{(b-d)t} - 1)/(be^{(b-d)t} - d)$ and $\beta = b(e^{(b-d)t} - 1)/(be^{(b-d)t} - d)$.
* `geomRatio_eq_div_mul_extinctionProb`: $\beta = (b/d)\,\alpha$ for $d \ne 0$.

## Implementation notes

* Where the denominator of $\alpha$ and $\beta$ vanishes ($be^{(b-d)t} = d$ for $b \ne d$, or
  $1 + bt = 0$ for $b = d$, which needs $b < 0$ or $t < 0$), both are $0$ by the convention
  $x / 0 = 0$, and the forms hold with these values. Powers $0^0$ in the sums are $1$.
* The coefficients of the $n$-th power of the power series $K = \sum_k p_k X^k$ are the $n$-fold
  convolution, and $K = (\alpha + (1 - \alpha - \beta)X) G$ with the geometric series
  $G = \sum_k \beta^k X^k$, whose $n$-th power, for $n \ge 1$, has the coefficients
  $\beta^k \binom{n-1+k}{n-1}$. Expanding $K^n$ through this product gives the first form, and
  expanding $K = \alpha + (1 - \alpha)(1 - \beta) X G$ by the binomial theorem gives the second.
* As in `MathlibExt.Probability.LinearBirthDeath`, the Markov chain is not constructed: the
  convolution, which for $b, d, t \ge 0$ is the law that the branching property gives, is taken as
  the definition of `transitionProb`. The estimation of the Malthusian parameter $b - d$ from
  observations at equidistant times is not treated here.

## References

* S. Tavaré, *The linear birth‒death process: an inferential retrospective*, Adv. Appl. Probab.
  50A (2018), 253–269, <https://doi.org/10.1017/apr.2018.84>: Section 2 ($\alpha(t)$ and
  $\beta(t)$, after Eq. (3)) and Section 2.1 (Eqs. (9), (11) and (12)), which are stated there for
  rates $\lambda, \mu > 0$, times $t \ge 0$ and $m = 0, 1, 2, \dots$ (Eq. (12) for
  $j = 1, 2, \dots$ and $m = j, j + 1, \dots$).
-/

@[expose] public section

open PowerSeries Finset

namespace MathlibExt.Probability.LinearBirthDeath

section Series

variable (b d t : ℝ)

/-- The sequence `prob b d t` (for $b, d, t \ge 0$, Kendall's law) as the power series
$\sum_k p_k X^k$, with $p_k$ = `prob b d t k`. -/
private noncomputable def kendallSeries : PowerSeries ℝ := PowerSeries.mk (prob b d t)

/-- The geometric series $\sum_k \beta^k X^k$. -/
private noncomputable def geomSeries (β : ℝ) : PowerSeries ℝ := rescale β (mk 1)

private theorem coeff_kendallSeries (n : ℕ) : coeff n (kendallSeries b d t) = prob b d t n :=
  coeff_mk _ _

private theorem coeff_kendallSeries_pow (x y : ℕ) :
    coeff y (kendallSeries b d t ^ x) = transitionProb b d t x y := by
  induction x generalizing y with
  | zero => simp [transitionProb, coeff_one]
  | succ x ih =>
    rw [pow_succ', coeff_mul]
    simp only [transitionProb, coeff_kendallSeries, ih]

private theorem geomSeries_mul (β : ℝ) : geomSeries β * (1 - C β * X) = 1 := by
  have h := congrArg (rescale β) (mk_one_mul_one_sub_eq_one ℝ)
  simpa [geomSeries, map_mul, map_sub, rescale_X] using h

private theorem coeff_geomSeries_pow (β : ℝ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    coeff k (geomSeries β ^ j) = β ^ k * ((j - 1 + k).choose (j - 1) : ℝ) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [geomSeries, ← map_pow, mk_one_pow_eq_mk_choose_add, coeff_rescale, coeff_mk]
  simp

private theorem kendallSeries_eq :
    kendallSeries b d t = C (extinctionProb b d t) +
      C ((1 - extinctionProb b d t) * (1 - geomRatio b d t)) * X *
        geomSeries (geomRatio b d t) := by
  ext n
  rcases n with _ | n
  · simp only [coeff_kendallSeries, prob, map_add, coeff_zero_C, mul_assoc, coeff_C_mul,
      coeff_zero_X_mul, mul_zero, add_zero]
  · simp only [coeff_kendallSeries, prob, map_add, coeff_C, Nat.succ_ne_zero, ite_false, zero_add,
      mul_assoc, coeff_C_mul, coeff_succ_X_mul, geomSeries, coeff_rescale, coeff_mk, Pi.one_apply,
      mul_one]

private theorem kendallSeries_eq_mul :
    kendallSeries b d t = (C (extinctionProb b d t) +
      C (1 - extinctionProb b d t - geomRatio b d t) * X) * geomSeries (geomRatio b d t) := by
  set a := extinctionProb b d t
  set β := geomRatio b d t
  have hG := geomSeries_mul β
  have h : kendallSeries b d t * (1 - C β * X) = C a + C (1 - a - β) * X := by
    rw [kendallSeries_eq]
    calc (C a + C ((1 - a) * (1 - β)) * X * geomSeries β) * (1 - C β * X)
        = C a * (1 - C β * X) + C ((1 - a) * (1 - β)) * X * (geomSeries β * (1 - C β * X)) := by
          ring
      _ = C a + C (1 - a - β) * X := by
          rw [hG]
          simp only [map_mul, map_sub, map_one]
          ring
  calc kendallSeries b d t = kendallSeries b d t * (geomSeries β * (1 - C β * X)) := by
        rw [hG, mul_one]
    _ = (kendallSeries b d t * (1 - C β * X)) * geomSeries β := by ring
    _ = (C a + C (1 - a - β) * X) * geomSeries β := by rw [h]

private theorem coeff_C_add_C_mul_X_pow (a c : ℝ) (n i : ℕ) :
    coeff i ((C a + C c * X) ^ n) = (n.choose i : ℝ) * c ^ i * a ^ (n - i) := by
  rw [add_comm, add_pow, map_sum]
  have h : ∀ k ∈ range (n + 1),
      coeff i ((C c * X) ^ k * C a ^ (n - k) * (n.choose k : PowerSeries ℝ)) =
        if i = k then (n.choose k : ℝ) * c ^ k * a ^ (n - k) else 0 := by
    intro k _
    have hk : (C c * X) ^ k * C a ^ (n - k) * (n.choose k : PowerSeries ℝ) =
        C ((n.choose k : ℝ) * c ^ k * a ^ (n - k)) * X ^ k := by
      simp only [map_mul, map_pow, map_natCast, mul_pow]
      ring
    rw [hk, coeff_C_mul_X_pow]
  rw [sum_congr rfl h, sum_ite_eq]
  split_ifs with hi
  · rfl
  · rw [mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

end Series

variable (b d t : ℝ)

/-- **Bailey's closed form of the transition probabilities.** For real numbers $b$, $d$ and $t$,
write $\alpha$ and $\beta$ for the values of `extinctionProb` and `geomRatio` at $b$, $d$ and $t$
(for $b, d, t \ge 0$, Kendall's extinction probability and geometric ratio):
$\alpha = d(e^{(b-d)t} - 1)/(be^{(b-d)t} - d)$ and $\beta = b(e^{(b-d)t} - 1)/(be^{(b-d)t} - d)$ if
$b \ne d$, and $\alpha = \beta = bt/(1 + bt)$ if $b = d$, where a zero denominator
($be^{(b-d)t} = d$, or $1 + bt = 0$, which needs $b < 0$ or $t < 0$) gives $\alpha = \beta = 0$ by
the convention $x / 0 = 0$. For integers $n \ge 1$ and $m \ge 0$, let $p(n \to m, t)$ be the value
of `transitionProb` at $b$, $d$, $t$, $n$ and $m$: the value at $m$ of the $n$-fold convolution of
the sequence $p_0 = \alpha$, $p_k = (1 - \alpha)(1 - \beta)\beta^{k-1}$ for $k \ge 1$. For
$b, d, t \ge 0$ this sequence is Kendall's law from one individual, and $p(n \to m, t)$ is the
transition probability from $n$ to $m$ individuals in time $t$ of the linear birth–death process
with per-capita birth rate $b$ and death rate $d$, as the branching property gives it. Bailey's
form is

$$p(n \to m, t) = \sum_{j=0}^{\min(m,n)} \binom{n}{j}\binom{n+m-j-1}{n-1}
\alpha^{n-j}\beta^{m-j}(1-\alpha-\beta)^j .$$

Powers $0^0$ in the sum are $1$. For $m = 0$ the sum is $\alpha^n$.

Source: S. Tavaré, "The linear birth‒death process: an inferential retrospective", Adv. Appl.
Probab. 50A (2018), 253–269, https://doi.org/10.1017/apr.2018.84, Section 2.1, Eq. (9), which is
stated there, after N. T. J. Bailey, for rates $\lambda, \mu > 0$, times $t \ge 0$ and
$m = 0, 1, 2, \dots$; here $b$, $d$ and $t$ are any real numbers and $n \ge 1$, and the proof is
derived here. -/
theorem transitionProb_eq_sum_choose_mul_choose {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    transitionProb b d t n m = ∑ j ∈ range (min m n + 1),
      (n.choose j : ℝ) * ((n + m - j - 1).choose (n - 1) : ℝ) *
        extinctionProb b d t ^ (n - j) * geomRatio b d t ^ (m - j) *
        (1 - extinctionProb b d t - geomRatio b d t) ^ j := by
  set a := extinctionProb b d t
  set β := geomRatio b d t
  rw [← coeff_kendallSeries_pow, kendallSeries_eq_mul, mul_pow, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : range (min m n + 1) ⊆ range (m + 1) := by
    intro j hj
    simp only [mem_range] at hj ⊢
    omega
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [coeff_C_add_C_mul_X_pow, coeff_geomSeries_pow β hn]
    have hidx : n - 1 + (m - j) = n + m - j - 1 := by omega
    rw [hidx]
    ring
  · intro j hj hj'
    simp only [mem_range] at hj hj'
    rw [coeff_C_add_C_mul_X_pow, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- **Transition probabilities by surviving families.** For real numbers $b$, $d$ and $t$, write
$\alpha$ and $\beta$ for the values of `extinctionProb` and `geomRatio` at $b$, $d$ and $t$ (for
$b, d, t \ge 0$, Kendall's extinction probability and geometric ratio):
$\alpha = d(e^{(b-d)t} - 1)/(be^{(b-d)t} - d)$ and $\beta = b(e^{(b-d)t} - 1)/(be^{(b-d)t} - d)$ if
$b \ne d$, and $\alpha = \beta = bt/(1 + bt)$ if $b = d$, where a zero denominator
($be^{(b-d)t} = d$, or $1 + bt = 0$, which needs $b < 0$ or $t < 0$) gives $\alpha = \beta = 0$ by
the convention $x / 0 = 0$. For integers $n \ge 0$ and $m \ge 1$, let $p(n \to m, t)$ be the value
of `transitionProb` at $b$, $d$, $t$, $n$ and $m$: the value at $m$ of the $n$-fold convolution of
the sequence $p_0 = \alpha$, $p_k = (1 - \alpha)(1 - \beta)\beta^{k-1}$ for $k \ge 1$, the
$0$-fold convolution being $1$ at $0$ and $0$ elsewhere. For $b, d, t \ge 0$ this sequence is
Kendall's law from one individual, and $p(n \to m, t)$ is the transition probability from $n$ to
$m$ individuals in time $t$ of the linear birth–death process with per-capita birth rate $b$ and
death rate $d$, as the branching property gives it. The form by surviving families is

$$p(n \to m, t) = \sum_{j=1}^{\min(n,m)} \binom{m-1}{j-1}\binom{n}{j}
\alpha^{n-j}\beta^{m-j}(1-\alpha)^j(1-\beta)^j .$$

Powers $0^0$ in the sum are $1$. For $n = 0$ the sum is empty and both sides are $0$.

Source: S. Tavaré, "The linear birth‒death process: an inferential retrospective", Adv. Appl.
Probab. 50A (2018), 253–269, https://doi.org/10.1017/apr.2018.84, Section 2.1, Eq. (11), which is
stated there for rates $\lambda, \mu > 0$, times $t \ge 0$ and $m = 0, 1, 2, \dots$, with the
negative binomial weights of Eq. (12), stated there for $j = 1, 2, \dots$ and
$m = j, j + 1, \dots$; here $b$, $d$ and $t$ are any real numbers and $m \ge 1$, and the proof is
derived here. -/
theorem transitionProb_eq_sum_choose_mul_survivors (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    transitionProb b d t n m = ∑ j ∈ Icc 1 (min n m),
      ((m - 1).choose (j - 1) : ℝ) * (n.choose j : ℝ) *
        extinctionProb b d t ^ (n - j) * geomRatio b d t ^ (m - j) *
        (1 - extinctionProb b d t) ^ j * (1 - geomRatio b d t) ^ j := by
  set a := extinctionProb b d t
  set β := geomRatio b d t
  have hK : kendallSeries b d t =
      C (1 - a) * (C (1 - β) * X * geomSeries β) + C a := by
    rw [kendallSeries_eq, map_mul]
    ring
  have hterm : ∀ j ∈ range (n + 1),
      coeff m ((C (1 - a) * (C (1 - β) * X * geomSeries β)) ^ j * C a ^ (n - j) *
        (n.choose j : PowerSeries ℝ)) =
        (n.choose j : ℝ) * (1 - a) ^ j * a ^ (n - j) * (1 - β) ^ j *
          (if j ≤ m then coeff (m - j) (geomSeries β ^ j) else 0) := by
    intro j _
    have hj : (C (1 - a) * (C (1 - β) * X * geomSeries β)) ^ j * C a ^ (n - j) *
        (n.choose j : PowerSeries ℝ) =
        C ((n.choose j : ℝ) * (1 - a) ^ j * a ^ (n - j) * (1 - β) ^ j) *
          (X ^ j * geomSeries β ^ j) := by
      simp only [map_mul, map_pow, map_natCast, mul_pow]
      ring
    rw [hj, coeff_C_mul, coeff_X_pow_mul']
  rw [← coeff_kendallSeries_pow, hK, add_pow, map_sum, sum_congr rfl hterm]
  have hsub : Icc 1 (min n m) ⊆ range (n + 1) := by
    intro j hj
    simp only [mem_Icc, mem_range] at hj ⊢
    omega
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun j hj => ?_
    simp only [mem_Icc] at hj
    simp only [show j ≤ m by omega, ite_true]
    rw [coeff_geomSeries_pow β hj.1]
    have hidx : j - 1 + (m - j) = m - 1 := by omega
    rw [hidx]
    ring
  · intro j hj hj'
    simp only [mem_range] at hj
    simp only [mem_Icc, not_and_or, not_le] at hj'
    rcases hj' with hj0 | hjm
    · have : j = 0 := by omega
      subst this
      simp [coeff_one, show m ≠ 0 by omega]
    · simp only [show ¬ j ≤ m by omega, ite_false, mul_zero]

/-- **Transition probabilities for distinct rates.** For real numbers $b \ne d$ and $t$, write
$E = e^{(b-d)t}$, $A = d(E - 1)/(bE - d)$ and $B = b(E - 1)/(bE - d)$ (for $b, d, t \ge 0$,
Kendall's extinction probability and geometric ratio; when $bE = d$, which needs $b < 0$ or $t < 0$,
both are $0$ by the convention $x / 0 = 0$). For integers $n, m \ge 1$, let $p(n \to m, t)$ be the
value of `transitionProb` at $b$, $d$, $t$, $n$ and $m$: the value at $m$ of the $n$-fold
convolution of the sequence $p_0 = A$, $p_k = (1 - A)(1 - B)B^{k-1}$ for $k \ge 1$. For
$b, d, t \ge 0$ this sequence is Kendall's law from one individual, and $p(n \to m, t)$ is the
transition probability from $n$ to $m$ individuals in time $t$ of the linear birth–death process
with per-capita birth rate $b$ and death rate $d$, as the branching property gives it. Both forms
hold:

$$p(n \to m, t) = \sum_{j=0}^{\min(m,n)} \binom{n}{j}\binom{n+m-j-1}{n-1}A^{n-j}B^{m-j}
(1-A-B)^j ,$$

and also

$$p(n \to m, t) = \sum_{j=1}^{\min(n,m)} \binom{m-1}{j-1}\binom{n}{j}A^{n-j}B^{m-j}
(1-A)^j(1-B)^j .$$

Powers $0^0$ in the sums are $1$.

Source: S. Tavaré, "The linear birth‒death process: an inferential retrospective", Adv. Appl.
Probab. 50A (2018), 253–269, https://doi.org/10.1017/apr.2018.84, Section 2 ($\alpha(t)$ and
$\beta(t)$ for $\lambda \ne \mu$, after Eq. (3)) and Section 2.1 (Eqs. (9), (11) and (12)), which
are stated there for rates $\lambda, \mu > 0$, times $t \ge 0$ and $m = 0, 1, 2, \dots$ (Eq. (12)
for $j = 1, 2, \dots$ and $m = j, j + 1, \dots$); here $b \ne d$ and $t$ are any real numbers and
$n, m \ge 1$, and the proof is derived here. -/
theorem transitionProb_eq_of_ne (hbd : b ≠ d) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let A := d * (Real.exp ((b - d) * t) - 1) / (b * Real.exp ((b - d) * t) - d)
    let B := b * (Real.exp ((b - d) * t) - 1) / (b * Real.exp ((b - d) * t) - d)
    transitionProb b d t n m = ∑ j ∈ range (min m n + 1),
        (n.choose j : ℝ) * ((n + m - j - 1).choose (n - 1) : ℝ) * A ^ (n - j) * B ^ (m - j) *
          (1 - A - B) ^ j ∧
      transitionProb b d t n m = ∑ j ∈ Icc 1 (min n m),
        ((m - 1).choose (j - 1) : ℝ) * (n.choose j : ℝ) * A ^ (n - j) * B ^ (m - j) *
          (1 - A) ^ j * (1 - B) ^ j := by
  have hA : extinctionProb b d t =
      d * (Real.exp ((b - d) * t) - 1) / (b * Real.exp ((b - d) * t) - d) := by
    simp [extinctionProb, hbd]
  have hB : geomRatio b d t =
      b * (Real.exp ((b - d) * t) - 1) / (b * Real.exp ((b - d) * t) - d) := by
    simp [geomRatio, hbd]
  have h1 := transitionProb_eq_sum_choose_mul_choose b d t hn m
  have h2 := transitionProb_eq_sum_choose_mul_survivors b d t n hm
  rw [hA, hB] at h1 h2
  exact ⟨h1, h2⟩

/-- **Kendall's geometric ratio is $b/d$ times the extinction probability.** For real numbers $b$
and $t$ and $d \ne 0$, the values $\beta$ and $\alpha$ of `geomRatio` and `extinctionProb` at $b$,
$d$ and $t$ (for $b, d, t \ge 0$, Kendall's geometric ratio and extinction probability) satisfy
$\beta = (b/d)\,\alpha$. Here $\beta = b(e^{(b-d)t} - 1)/(be^{(b-d)t} - d)$ and
$\alpha = d(e^{(b-d)t} - 1)/(be^{(b-d)t} - d)$ for $b \ne d$, and $\alpha = \beta = bt/(1 + bt)$
and $b/d = 1$ for $b = d$, where a zero denominator ($be^{(b-d)t} = d$, or $1 + bt = 0$, which
needs $b < 0$ or $t < 0$) gives $\alpha = \beta = 0$ by the convention $x / 0 = 0$.

Source: S. Tavaré, "The linear birth‒death process: an inferential retrospective", Adv. Appl.
Probab. 50A (2018), 253–269, https://doi.org/10.1017/apr.2018.84, Section 2, after Eq. (3)
($\beta(t) = (\lambda/\mu)\,\alpha(t)$), which is stated there for rates $\lambda, \mu > 0$ with
$\lambda \ne \mu$; here $b$ and $t$ are any real numbers and $d \ne 0$, and the proof is derived
here. -/
theorem geomRatio_eq_div_mul_extinctionProb (hd : d ≠ 0) :
    geomRatio b d t = b / d * extinctionProb b d t := by
  unfold geomRatio extinctionProb
  split_ifs with h
  · subst h
    rw [div_self hd, one_mul]
  · rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ b hd]

end MathlibExt.Probability.LinearBirthDeath
