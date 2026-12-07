/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Dirichlet's asymptotic for the divisor summatory function

Dirichlet's hyperbola method: with $s = \lfloor \sqrt N \rfloor$, the lattice points $(a, b)$ with
$a, b \ge 1$ and $ab \le N$ have $a \le s$ or $b \le s$, so
$\sum_{m \le N} \tau(m) = 2 \sum_{a \le s} \lfloor N / a \rfloor - s^2$. The harmonic sum up to $s$
lies between $\log s + \gamma$ and $\log (s + 1) + \gamma$ (Mathlib's two Euler–Mascheroni
sequences), which gives $D(x) = x \log x + (2\gamma - 1) x + O(\sqrt x)$ with the constant $6$.

## References

* Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted Fractions with a Common
  Numerator*, Journal of Integer Sequences 27 (2024), Article 24.2.5, Theorem 6.
* Tom M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976, Theorem 3.3.
-/

namespace MetaMathlibExt

open Finset

-- For `1 ≤ a`, the `b ∈ [1, N]` with `a b ≤ N` are those with `b ≤ N / a`.
private theorem card_filter_mul_le (N a t : ℕ) (ha : 1 ≤ a) :
    ((Icc 1 N).filter fun b => a * b ≤ N ∧ a ≤ t).card = if a ≤ t then N / a else 0 := by
  split_ifs with hat
  · have : (Icc 1 N).filter (fun b => a * b ≤ N ∧ a ≤ t) = Icc 1 (N / a) := by
      ext b
      simp only [mem_filter, mem_Icc, Nat.le_div_iff_mul_le (by omega : 0 < a)]
      constructor
      · rintro ⟨⟨h1, -⟩, h2, -⟩
        exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by nlinarith⟩, by linarith, hat⟩
    rw [this, Nat.card_Icc, Nat.add_sub_cancel]
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun _ _ h => hat h.2

-- The lattice points of the hyperbola region with first coordinate at most `t ≤ N`.
private theorem card_filter_fst_le (N t : ℕ) (ht : t ≤ N) :
    (((Icc 1 N ×ˢ Icc 1 N).filter fun p => p.1 * p.2 ≤ N).filter fun p => p.1 ≤ t).card =
      ∑ a ∈ Icc 1 t, N / a := by
  rw [filter_filter, card_filter, sum_product]
  have hinner (a : ℕ) (ha : a ∈ Icc 1 N) :
      ∑ b ∈ Icc 1 N, (if a * b ≤ N ∧ a ≤ t then 1 else 0) = if a ≤ t then N / a else 0 := by
    rw [← card_filter]
    exact card_filter_mul_le N a t (mem_Icc.mp ha).1
  rw [sum_congr rfl hinner, ← sum_filter]
  congr 1
  ext a
  simp only [mem_filter, mem_Icc]
  omega

-- The same count with the roles of the coordinates exchanged.
private theorem card_filter_snd_le (N t : ℕ) (ht : t ≤ N) :
    (((Icc 1 N ×ˢ Icc 1 N).filter fun p => p.1 * p.2 ≤ N).filter fun p => p.2 ≤ t).card =
      ∑ a ∈ Icc 1 t, N / a := by
  rw [← card_filter_fst_le N t ht]
  refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [Prod.fst_swap, Prod.snd_swap, mul_comm]; exact hp.1.2⟩,
      hp.2⟩
  · intro p _ q _ h
    exact Prod.swap_injective h
  · intro q hq
    refine ⟨q.swap, ?_, Prod.swap_swap q⟩
    simp only [mem_filter, mem_product] at hq ⊢
    exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, by rw [Prod.fst_swap, Prod.snd_swap, mul_comm]; exact hq.1.2⟩,
      hq.2⟩

-- Dirichlet's hyperbola identity for the divisor summatory function.
private theorem sum_div_add_sqrt_mul_sqrt (N : ℕ) :
    ∑ a ∈ Icc 1 N, N / a + Nat.sqrt N * Nat.sqrt N = 2 * ∑ a ∈ Icc 1 (Nat.sqrt N), N / a := by
  set s := Nat.sqrt N
  have hsN : s ≤ N := Nat.sqrt_le_self N
  have hss : s * s ≤ N := Nat.sqrt_le N
  have hlt : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  set T := (Icc 1 N ×ˢ Icc 1 N).filter fun p => p.1 * p.2 ≤ N
  have hunion : T.filter (fun p => p.1 ≤ s) ∪ T.filter (fun p => p.2 ≤ s) = T := by
    rw [← filter_or]
    refine filter_true_of_mem fun p hp => ?_
    simp only [T, mem_filter] at hp
    by_contra! h
    have : (s + 1) * (s + 1) ≤ p.1 * p.2 := Nat.mul_le_mul h.1 h.2
    omega
  have hinter : T.filter (fun p => p.1 ≤ s) ∩ T.filter (fun p => p.2 ≤ s) =
      Icc 1 s ×ˢ Icc 1 s := by
    rw [← filter_and]
    ext p
    simp only [T, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h1, -⟩, h2, -⟩, -⟩, h3, h4⟩
      exact ⟨⟨h1, h3⟩, h2, h4⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩
      exact ⟨⟨⟨⟨h1, by omega⟩, h2, by omega⟩,
        (Nat.mul_le_mul h3 h4).trans hss⟩, h3, h4⟩
  have hT : T.card = ∑ a ∈ Icc 1 N, N / a := by
    rw [← card_filter_fst_le N N le_rfl]
    congr 1
    exact (filter_true_of_mem fun p hp => by
      simp only [T, mem_filter, mem_product, mem_Icc] at hp; exact hp.1.1.2).symm
  have h := card_union_add_card_inter (T.filter fun p => p.1 ≤ s) (T.filter fun p => p.2 ≤ s)
  rw [hunion, hinter, card_product, Nat.card_Icc, Nat.add_sub_cancel, hT,
    card_filter_fst_le N s hsN, card_filter_snd_le N s hsN] at h
  omega

/-- **Dirichlet's asymptotic for the divisor summatory function.** Let $\tau(m)$ be the number of
positive divisors of $m$, let $D(x) = \sum_{1 \le m \le x} \tau(m)$ for real $x$, and let
$\gamma$ be the Euler–Mascheroni constant. There is a real constant $C$ such that
$|D(x) - (x \log x + (2\gamma - 1)\, x)| \le C \sqrt{x}$ for every real $x \ge 1$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Theorem 6 (`jis-2024-24.2.5-thm-6`). -/
public theorem divisor_summatory_asymptotic :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (m.divisors.card : ℝ)) -
          (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)| ≤
        C * Real.sqrt x := by
  refine ⟨6, fun x hx => ?_⟩
  set N := ⌊x⌋₊ with hNdef
  set s := Nat.sqrt N with hsdef
  have hx0 : 0 ≤ x := by linarith
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by simpa using hN1)
  have hss : s * s ≤ N := Nat.sqrt_le N
  have hlt : N + 1 ≤ (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  have hS1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hSS : (s : ℝ) * s ≤ x := le_trans (by exact_mod_cast hss) hNx
  have hxS : x < ((s : ℝ) + 1) * ((s : ℝ) + 1) :=
    lt_of_lt_of_le hxN (by exact_mod_cast hlt)
  set S : ℝ := (s : ℝ) with hSdef
  have hS0 : (0 : ℝ) < S := by linarith
  set y := Real.sqrt x with hydef
  have hy2 : y * y = x := Real.mul_self_sqrt hx0
  have hy0 : 0 ≤ y := Real.sqrt_nonneg x
  have hSy : S ≤ y := Real.le_sqrt_of_sq_le (by nlinarith)
  have hyS : y < S + 1 := by nlinarith
  have hy1 : 0 < y := by linarith
  -- The hyperbola identity, in `ℝ`.
  set Q : ℝ := ∑ a ∈ Icc 1 s, ((N / a : ℕ) : ℝ) with hQdef
  have hD : ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) = 2 * Q - S * S := by
    have h : ∑ n ∈ Icc 1 N, n.divisors.card = ∑ d ∈ Icc 1 N, N / d := by
      rw [show Icc 1 N = Ioc 0 N from Icc_add_one_left_eq_Ioc 0 N]
      simpa only [ArithmeticFunction.sigma_zero_apply] using
        ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N
    have h2 := sum_div_add_sqrt_mul_sqrt N
    rw [← hsdef, ← h] at h2
    have h3 : (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)) + S * S = 2 * Q := by
      rw [hSdef, hQdef]; exact_mod_cast h2
    linarith
  -- The harmonic sum up to `s`.
  set H : ℝ := ∑ a ∈ Icc 1 s, (1 / (a : ℝ)) with hHdef
  have hH : (harmonic s : ℝ) = H := by
    simp only [hHdef, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  have hQup : Q ≤ x * H := by
    rw [hHdef, mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [← Nat.floor_div_natCast, mul_one_div]
    exact Nat.floor_le (div_nonneg hx0 (Nat.cast_nonneg a))
  have hQlo : x * H - S ≤ Q := by
    have hcard : ∑ _a ∈ Icc 1 s, (1 : ℝ) = S := by simp [hSdef]
    rw [hHdef, mul_sum, ← hcard, ← sum_sub_distrib]
    refine sum_le_sum fun a ha => ?_
    rw [← Nat.floor_div_natCast, mul_one_div]
    linarith [Nat.lt_floor_add_one (x / a)]
  -- The Euler–Mascheroni bounds on `H`.
  have hγlo : Real.log S + Real.eulerMascheroniConstant ≤ H := by
    have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' s
    have hs0 : s ≠ 0 := by omega
    simp only [Real.eulerMascheroniSeq', hs0, ↓reduceIte, hH] at h
    linarith
  have hγup : H ≤ Real.log (S + 1) + Real.eulerMascheroniConstant := by
    have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant s
    rw [Real.eulerMascheroniSeq, hH] at h
    linarith
  -- Logarithms.
  have hlogx : Real.log x = 2 * Real.log y := by
    rw [← hy2, Real.log_mul hy1.ne' hy1.ne']; ring
  have hL12 : Real.log S ≤ Real.log y := Real.log_le_log hS0 hSy
  have hL23 : Real.log y ≤ Real.log (S + 1) := Real.log_le_log hy1 hyS.le
  have hL13 : Real.log (S + 1) - Real.log S ≤ 1 / S := by
    rw [← Real.log_div (by linarith) hS0.ne']
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < (S + 1) / S)
    have hdiv : (S + 1) / S - 1 = 1 / S := by field_simp; ring
    linarith
  have hxS' : x * (1 / S) ≤ 2 * y := by
    rw [mul_one_div, div_le_iff₀ hS0]
    nlinarith
  have hA : x * (Real.log (S + 1) - Real.log y) ≤ 2 * y :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hx0) hxS'
  have hB : x * (Real.log y - Real.log S) ≤ 2 * y :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hx0) hxS'
  have hA0 : 0 ≤ x * (Real.log (S + 1) - Real.log y) := mul_nonneg hx0 (by linarith)
  have hB0 : 0 ≤ x * (Real.log y - Real.log S) := mul_nonneg hx0 (by linarith)
  have hHup : x * H ≤ x * (Real.log (S + 1) + Real.eulerMascheroniConstant) :=
    mul_le_mul_of_nonneg_left hγup hx0
  have hHlo : x * (Real.log S + Real.eulerMascheroniConstant) ≤ x * H :=
    mul_le_mul_of_nonneg_left hγlo hx0
  have hsq : x - S * S ≤ 2 * y := by nlinarith
  rw [hD, hlogx, abs_le]
  constructor <;> nlinarith

end MetaMathlibExt
