/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform polynomial approximations with remainder

To compute the first few terms of `q`-expansions of products and quotients of modular forms
together with a uniform bound on the remainder, we record the statement

`‖f x - P(w x)‖ ≤ C ‖w x‖ ^ N` for all `x ∈ s`,

written `ApproxOn s w f P N`, where `w` is a "nome" (in practice `q = e^{2πiz}` or
`q^{1/2} = e^{πiz}` on a region `Im z > c`) with `‖w‖ ≤ 1` on `s`, and `P` is a complex
polynomial. These statements are stable under sums, products, powers and truncation of the
polynomial modulo `X ^ N`, so the expansion of a polynomial expression in modular forms follows
from the expansions of the forms by finite polynomial arithmetic.

## Main definitions

* `ApproxOn s w f P N`: `f = P(w) + O(‖w‖ ^ N)` uniformly on `s`.

## Main statements

* `ApproxOn.add`, `ApproxOn.sub`, `ApproxOn.const_mul`, `ApproxOn.mul`, `ApproxOn.pow`: closure
  under ring operations.
* `ApproxOn.trunc`: replace the polynomial by one agreeing with it modulo `X ^ N`.
* `ApproxOn.of_hasSum`: the truncation of a power series in `w` with polynomially bounded
  coefficients.
* `ApproxOn.div_self`, `ApproxOn.comp_sq`: divide by `w`, substitute `w = v ^ 2`.
-/

namespace MathlibExt.QSeries

open Polynomial

noncomputable section

variable {α : Type*} {s : Set α} {w f g : α → ℂ} {P Q : ℂ[X]} {N : ℕ}

/-- For a set $s$ in a type $\alpha$, functions $w, f : \alpha \to \mathbb{C}$, a complex polynomial
$P$ and $N \in \mathbb{N}$, `ApproxOn s w f P N` states that $f = P(w) + O(\lvert w\rvert^N)$
uniformly on $s$: there is a real $C$ with
$\lvert f(x) - P(w(x))\rvert \le C \lvert w(x)\rvert^N$ for all $x \in s$. -/
@[expose] public def ApproxOn (s : Set α) (w : α → ℂ) (f : α → ℂ) (P : ℂ[X]) (N : ℕ) : Prop :=
  ∃ C, ∀ x ∈ s, ‖f x - P.eval (w x)‖ ≤ C * ‖w x‖ ^ N

/-- A polynomial is bounded on the closed unit disc by the sum of the norms of its
coefficients. -/
private theorem norm_eval_le_of_norm_le_one (P : ℂ[X]) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖P.eval x‖ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)

private lemma mul_pow_le_abs {C a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : C * a ≤ |C| :=
  (mul_le_mul_of_nonneg_right (le_abs_self C) ha0).trans
    (mul_le_of_le_one_right (abs_nonneg C) ha1)

namespace ApproxOn

/-- If $f(x) = P(w(x))$ for every $x \in s$, then $f = P(w) + O(\lvert w\rvert^N)$ uniformly on $s$
for every $N \in \mathbb{N}$. -/
public theorem of_eq (h : ∀ x ∈ s, f x = P.eval (w x)) : ApproxOn s w f P N :=
  ⟨0, fun x hx => by simp [h x hx]⟩

/-- If $f = P(w) + O(\lvert w\rvert^N)$ uniformly on $s$ and $f(x) = g(x)$ for every $x \in s$,
then $g = P(w) + O(\lvert w\rvert^N)$ uniformly on $s$. -/
public theorem congr (h : ApproxOn s w f P N) (hfg : ∀ x ∈ s, f x = g x) :
    ApproxOn s w g P N := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun x hx => by rw [← hfg x hx]; exact hC x hx⟩

/-- If $f = P(w) + O(\lvert w\rvert^N)$ uniformly on $s$ and the complex polynomials $P$ and $Q$
satisfy $P(x) = Q(x)$ for every $x \in \mathbb{C}$, then $f = Q(w) + O(\lvert w\rvert^N)$ uniformly
on $s$. -/
public theorem congr_poly (h : ApproxOn s w f P N) (hPQ : ∀ x : ℂ, P.eval x = Q.eval x) :
    ApproxOn s w f Q N := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun x hx => by rw [← hPQ]; exact hC x hx⟩

/-- If $f = P(w) + O(\lvert w\rvert^N)$ and $g = Q(w) + O(\lvert w\rvert^N)$ uniformly on $s$, then
$f + g = (P + Q)(w) + O(\lvert w\rvert^N)$ uniformly on $s$. -/
public theorem add (hf : ApproxOn s w f P N) (hg : ApproxOn s w g Q N) :
    ApproxOn s w (fun x => f x + g x) (P + Q) N := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun x hx => ?_⟩
  rw [eval_add, add_mul]
  calc ‖f x + g x - (P.eval (w x) + Q.eval (w x))‖
      = ‖(f x - P.eval (w x)) + (g x - Q.eval (w x))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hC x hx) (hD x hx))

/-- If $f = P(w) + O(\lvert w\rvert^N)$ and $g = Q(w) + O(\lvert w\rvert^N)$ uniformly on $s$, then
$f - g = (P - Q)(w) + O(\lvert w\rvert^N)$ uniformly on $s$. -/
public theorem sub (hf : ApproxOn s w f P N) (hg : ApproxOn s w g Q N) :
    ApproxOn s w (fun x => f x - g x) (P - Q) N := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun x hx => ?_⟩
  rw [eval_sub, add_mul]
  calc ‖f x - g x - (P.eval (w x) - Q.eval (w x))‖
      = ‖(f x - P.eval (w x)) - (g x - Q.eval (w x))‖ := by congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hC x hx) (hD x hx))

/-- If $f = P(w) + O(\lvert w\rvert^N)$ uniformly on $s$ and $c \in \mathbb{C}$, then
$c f = (c P)(w) + O(\lvert w\rvert^N)$ uniformly on $s$. -/
public theorem const_mul (c : ℂ) (hf : ApproxOn s w f P N) :
    ApproxOn s w (fun x => c * f x) (C c * P) N := by
  obtain ⟨D, hD⟩ := hf
  refine ⟨‖c‖ * D, fun x hx => ?_⟩
  rw [eval_mul, eval_C, ← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hD x hx) (norm_nonneg c)

/-- If $f = P(w) + O(\lvert w\rvert^N)$ uniformly on $s$ and $\lvert w(x)\rvert \le 1$ for every
$x \in s$, then $f$ is bounded on $s$: there is a real $M$ with $\lvert f(x)\rvert \le M$ for all
$x \in s$. -/
public theorem bounded (hf : ApproxOn s w f P N) (hw : ∀ x ∈ s, ‖w x‖ ≤ 1) :
    ∃ M, ∀ x ∈ s, ‖f x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨(∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖) + |C|, fun x hx => ?_⟩
  calc ‖f x‖ = ‖P.eval (w x) + (f x - P.eval (w x))‖ := by congr 1; ring
    _ ≤ ‖P.eval (w x)‖ + ‖f x - P.eval (w x)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (norm_eval_le_of_norm_le_one P (hw x hx))
        ((hC x hx).trans (mul_pow_le_abs (by positivity)
          (pow_le_one₀ (norm_nonneg _) (hw x hx))))

/-- If $f = P(w) + O(\lvert w\rvert^N)$ and $g = Q(w) + O(\lvert w\rvert^N)$ uniformly on $s$, and
$\lvert w(x)\rvert \le 1$ for every $x \in s$, then $f g = (P Q)(w) + O(\lvert w\rvert^N)$
uniformly on $s$. -/
public theorem mul (hf : ApproxOn s w f P N) (hg : ApproxOn s w g Q N)
    (hw : ∀ x ∈ s, ‖w x‖ ≤ 1) : ApproxOn s w (fun x => f x * g x) (P * Q) N := by
  obtain ⟨M, hM⟩ := hg.bounded hw
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  set B := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖
  refine ⟨C * M + B * D, fun x hx => ?_⟩
  have hB : ‖P.eval (w x)‖ ≤ B := norm_eval_le_of_norm_le_one P (hw x hx)
  have hC0 : 0 ≤ C * ‖w x‖ ^ N := (norm_nonneg _).trans (hC x hx)
  rw [eval_mul]
  calc ‖f x * g x - P.eval (w x) * Q.eval (w x)‖
      = ‖(f x - P.eval (w x)) * g x + P.eval (w x) * (g x - Q.eval (w x))‖ := by
        congr 1; ring
    _ ≤ ‖f x - P.eval (w x)‖ * ‖g x‖ + ‖P.eval (w x)‖ * ‖g x - Q.eval (w x)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ (C * ‖w x‖ ^ N) * M + B * (D * ‖w x‖ ^ N) := by
        gcongr
        · exact hC x hx
        · exact hM x hx
        · exact (norm_nonneg _).trans hB
        · exact hD x hx
    _ = (C * M + B * D) * ‖w x‖ ^ N := by ring

/-- If $f = P(w) + O(\lvert w\rvert^N)$ uniformly on $s$ and $\lvert w(x)\rvert \le 1$ for every
$x \in s$, then $f^k = P^k(w) + O(\lvert w\rvert^N)$ uniformly on $s$ for every
$k \in \mathbb{N}$. -/
public theorem pow (hf : ApproxOn s w f P N) (hw : ∀ x ∈ s, ‖w x‖ ≤ 1) (k : ℕ) :
    ApproxOn s w (fun x => f x ^ k) (P ^ k) N := by
  induction k with
  | zero => exact of_eq fun x _ => by simp
  | succ k ih => simpa [pow_succ] using ih.mul hf hw

/-- Truncation: let $f = P(w) + O(\lvert w\rvert^N)$ uniformly on $s$, with
$\lvert w(x)\rvert \le 1$ for every $x \in s$, and let $Q$, $S$ be complex polynomials with
$P(x) = Q(x) + x^N S(x)$ for every $x \in \mathbb{C}$. Then $f = Q(w) + O(\lvert w\rvert^N)$
uniformly on $s$. -/
public theorem trunc (hf : ApproxOn s w f P N) (hw : ∀ x ∈ s, ‖w x‖ ≤ 1) (S : ℂ[X])
    (hPQ : ∀ x : ℂ, P.eval x = Q.eval x + x ^ N * S.eval x) : ApproxOn s w f Q N := by
  obtain ⟨C, hC⟩ := hf
  set B := ∑ i ∈ Finset.range (S.natDegree + 1), ‖S.coeff i‖
  refine ⟨C + B, fun x hx => ?_⟩
  have hB : ‖S.eval (w x)‖ ≤ B := norm_eval_le_of_norm_le_one S (hw x hx)
  calc ‖f x - Q.eval (w x)‖ = ‖(f x - P.eval (w x)) + w x ^ N * S.eval (w x)‖ := by
        rw [hPQ]; congr 1; ring
    _ ≤ ‖f x - P.eval (w x)‖ + ‖w x‖ ^ N * ‖S.eval (w x)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow]
    _ ≤ C * ‖w x‖ ^ N + ‖w x‖ ^ N * B := by gcongr; exact hC x hx
    _ = (C + B) * ‖w x‖ ^ N := by ring

/-- If $f = P(w) + O(\lvert w\rvert^N)$ uniformly on $s$, $\lvert w(x)\rvert \le 1$ for every
$x \in s$ and $M \le N$, then $f = P(w) + O(\lvert w\rvert^M)$ uniformly on $s$. -/
public theorem mono {M : ℕ} (hf : ApproxOn s w f P N) (hw : ∀ x ∈ s, ‖w x‖ ≤ 1)
    (hMN : M ≤ N) : ApproxOn s w f P M := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|C|, fun x hx => (hC x hx).trans ?_⟩
  calc C * ‖w x‖ ^ N ≤ |C| * ‖w x‖ ^ N :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * ‖w x‖ ^ M :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) (hw x hx) hMN)
          (abs_nonneg C)

/-- If $f = O(\lvert w\rvert^N)$ uniformly on $s$, that is, $f$ is approximated by the zero
polynomial, then there is a real $C$ with $\lvert f(x)\rvert \le C \lvert w(x)\rvert^N$ for all
$x \in s$. -/
public theorem norm_le (hf : ApproxOn s w f 0 N) : ∃ C, ∀ x ∈ s, ‖f x‖ ≤ C * ‖w x‖ ^ N := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun x hx => by simpa using hC x hx⟩

/-- The product of a function approximated by `0` to order `a` and one approximated by `0` to
order `b` is approximated by `0` to order `a + b`. -/
private theorem zero_mul_zero {a b : ℕ} (hf : ApproxOn s w f 0 a) (hg : ApproxOn s w g 0 b) :
    ApproxOn s w (fun x => f x * g x) 0 (a + b) := by
  obtain ⟨C, hC⟩ := hf.norm_le
  obtain ⟨D, hD⟩ := hg.norm_le
  refine ⟨C * D, fun x hx => ?_⟩
  rw [eval_zero, sub_zero, norm_mul, pow_add]
  calc ‖f x‖ * ‖g x‖ ≤ (C * ‖w x‖ ^ a) * (D * ‖w x‖ ^ b) :=
        mul_le_mul (hC x hx) (hD x hx) (norm_nonneg _) ((norm_nonneg _).trans (hC x hx))
    _ = C * D * (‖w x‖ ^ a * ‖w x‖ ^ b) := by ring

/-- If $f = O(\lvert w\rvert^a)$ uniformly on $s$ (approximation by the zero polynomial), then
$f^k = O(\lvert w\rvert^{k a})$ uniformly on $s$ for every $k \in \mathbb{N}$. -/
public theorem zero_pow {a : ℕ} (hf : ApproxOn s w f 0 a) (k : ℕ) :
    ApproxOn s w (fun x => f x ^ k) 0 (k * a) := by
  induction k with
  | zero => exact ⟨1, fun x _ => by simp⟩
  | succ k ih =>
    have h := ih.zero_mul_zero hf
    rw [← Nat.succ_mul] at h
    exact h.congr fun x _ => by ring

/-- If $f = O(\lvert w\rvert^N)$ uniformly on $s$ (approximation by the zero polynomial) and
$\lvert g(x)\rvert \le M$ for every $x \in s$, for a real $M$, then $f g = O(\lvert w\rvert^N)$
uniformly on $s$. -/
public theorem zero_mul_bounded (hf : ApproxOn s w f 0 N) {M : ℝ}
    (hg : ∀ x ∈ s, ‖g x‖ ≤ M) : ApproxOn s w (fun x => f x * g x) 0 N := by
  obtain ⟨C, hC⟩ := hf.norm_le
  refine ⟨C * M, fun x hx => ?_⟩
  rw [eval_zero, sub_zero, norm_mul]
  calc ‖f x‖ * ‖g x‖ ≤ (C * ‖w x‖ ^ N) * M :=
        mul_le_mul (hC x hx) (hg x hx) (norm_nonneg _) ((norm_nonneg _).trans (hC x hx))
    _ = C * M * ‖w x‖ ^ N := by ring

/-- Division by $w$: if $f = w P(w) + O(\lvert w\rvert^{N+1})$ uniformly on $s$ and
$w(x) \ne 0$ for every $x \in s$, then $f / w = P(w) + O(\lvert w\rvert^N)$ uniformly on $s$. -/
public theorem div_self (hf : ApproxOn s w f (X * P) (N + 1)) (hw0 : ∀ x ∈ s, w x ≠ 0) :
    ApproxOn s w (fun x => f x / w x) P N := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun x hx => ?_⟩
  have hw : w x ≠ 0 := hw0 x hx
  have hn : 0 < ‖w x‖ := norm_pos_iff.mpr hw
  have h := hC x hx
  rw [eval_mul, eval_X] at h
  have he : f x / w x - P.eval (w x) = (f x - w x * P.eval (w x)) / w x := by
    field_simp
  rw [he, norm_div]
  rw [div_le_iff₀ hn]
  calc ‖f x - w x * P.eval (w x)‖ ≤ C * ‖w x‖ ^ (N + 1) := h
    _ = C * ‖w x‖ ^ N * ‖w x‖ := by ring

/-- Substitution $w = v^2$: if $f = P(w) + O(\lvert w\rvert^N)$ uniformly on $s$ and
$w(x) = v(x)^2$ for every $x \in s$, then $f = P(v^2) + O(\lvert v\rvert^{2N})$ uniformly on $s$. -/
public theorem comp_sq {v : α → ℂ} (hf : ApproxOn s w f P N) (hv : ∀ x ∈ s, w x = v x ^ 2) :
    ApproxOn s v f (P.comp (X ^ 2)) (2 * N) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun x hx => ?_⟩
  have h := hC x hx
  rw [hv x hx, norm_pow, ← pow_mul] at h
  simpa [eval_comp] using h

/-- Truncation of a power series in $w$ with polynomially growing coefficients: let
$a : \mathbb{N} \to \mathbb{C}$, $k \in \mathbb{N}$ and real $K$, $\rho$ with $0 < \rho < 1$, such
that $\lvert a_n\rvert \le K (n + 1)^k$ for every $n$, and for every $x \in s$,
$\lvert w(x)\rvert \le \rho$ and $\sum_{n \ge 0} a_n w(x)^n$ converges to $f(x)$. Then for every
$N \in \mathbb{N}$, $f = \sum_{n < N} a_n w^n + O(\lvert w\rvert^N)$ uniformly on $s$. -/
public theorem of_hasSum {a : ℕ → ℂ} {k : ℕ} {K ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hwρ : ∀ x ∈ s, ‖w x‖ ≤ ρ) (ha : ∀ n, ‖a n‖ ≤ K * ((n : ℝ) + 1) ^ k)
    (hf : ∀ x ∈ s, HasSum (fun n => a n * w x ^ n) (f x)) (N : ℕ) :
    ApproxOn s w f (∑ n ∈ Finset.range N, C (a n) * X ^ n) N := by
  -- summability of the majorant `K (n + N + 1) ^ k ρ ^ n`
  have hsum0 : Summable fun n : ℕ => ((n : ℝ) ^ k) * ρ ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hρ0.le])
  have hsum1 : Summable fun n : ℕ => (((n + (N + 1) : ℕ) : ℝ) ^ k) * ρ ^ (n + (N + 1)) :=
    (summable_nat_add_iff (N + 1)).mpr hsum0
  have hsum : Summable fun n : ℕ => K * (((n : ℝ) + N + 1) ^ k * ρ ^ n) := by
    refine (hsum1.mul_left (K / ρ ^ (N + 1))).congr fun n => ?_
    have hρ : ρ ^ (N + 1) ≠ 0 := pow_ne_zero _ hρ0.ne'
    rw [pow_add]
    push_cast
    field_simp
    ring
  refine ⟨∑' n : ℕ, K * (((n : ℝ) + N + 1) ^ k * ρ ^ n), fun x hx => ?_⟩
  have htail : HasSum (fun n => a (n + N) * w x ^ (n + N))
      (f x - ∑ n ∈ Finset.range N, a n * w x ^ n) :=
    (hasSum_nat_add_iff' N).mpr (hf x hx)
  have heval : (∑ n ∈ Finset.range N, C (a n) * X ^ n).eval (w x) =
      ∑ n ∈ Finset.range N, a n * w x ^ n := by
    simp [eval_finsetSum]
  rw [heval]
  refine (htail.norm_le_of_bounded (hsum.hasSum.mul_left (‖w x‖ ^ N)) fun n => ?_).trans_eq
    (mul_comm _ _)
  have hwn : ‖w x‖ ^ n ≤ ρ ^ n := pow_le_pow_left₀ (norm_nonneg _) (hwρ x hx) n
  calc ‖a (n + N) * w x ^ (n + N)‖ = ‖a (n + N)‖ * (‖w x‖ ^ n * ‖w x‖ ^ N) := by
        rw [norm_mul, norm_pow, pow_add]
    _ ≤ (K * (((n + N : ℕ) : ℝ) + 1) ^ k) * (ρ ^ n * ‖w x‖ ^ N) :=
        mul_le_mul (ha (n + N)) (mul_le_mul_of_nonneg_right hwn (by positivity)) (by positivity)
          ((norm_nonneg _).trans (ha (n + N)))
    _ = ‖w x‖ ^ N * (K * (((n : ℝ) + N + 1) ^ k * ρ ^ n)) := by push_cast; ring

end ApproxOn

end

end MathlibExt.QSeries
