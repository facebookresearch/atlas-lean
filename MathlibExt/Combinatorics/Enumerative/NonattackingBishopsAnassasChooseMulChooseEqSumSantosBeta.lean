/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Santos's expansion of a product of binomial coefficients

We expand a binomial coefficient at a doubled argument, use Chu–Vandermonde to expand the
product, and collect the coefficients in the binomial basis.

## References

* Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
  Journal of Integer Sequences 28 (2025), Article 25.8.6, Lemma 9.
-/

namespace MetaMathlibExt

open Finset

private lemma weighted_vandermonde (u v : ℂ) (b j : ℕ) (hj : j ≤ b) :
    (∑ a ∈ range (b + 1), (a.choose j : ℂ) * Ring.choose u a * Ring.choose v (b - a)) =
      Ring.choose u j * Ring.choose (u + v - j) (b - j) := by
  rw [← sum_range_add_sum_Ico _ (by omega : j ≤ b + 1)]
  have hz : (∑ a ∈ range j, (a.choose j : ℂ) * Ring.choose u a * Ring.choose v (b - a)) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp ha)]
    simp
  rw [hz, zero_add, sum_Ico_eq_sum_range]
  rw [show b + 1 - j = b - j + 1 by omega]
  have hv := Ring.add_choose_eq (b - j) (Commute.all (u - j) v)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  rw [show u + v - j = (u - j) + v by ring, hv, mul_sum]
  apply sum_congr rfl
  intro r hr
  have hr' := mem_range.mp hr
  dsimp
  have h := Ring.choose_smul_choose u (n := j + r) (k := j) (by omega)
  rw [nsmul_eq_mul, Nat.add_sub_cancel_left] at h
  rw [h, show b - (j + r) = b - j - r by omega]
  ring
private lemma shifted_product (p b : ℕ) (t v : ℂ) :
    (∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - v) a * Ring.choose v (b - a) *
      Ring.choose (t + a) (p + b)) =
        Ring.choose t p * Ring.choose (t + b - v) b := by
  have he (a : ℕ) : Ring.choose (t + a) (p + b) =
      ∑ j ∈ range (p + b + 1), (a.choose j : ℂ) * Ring.choose t (p + b - j) := by
    rw [add_comm t (a : ℂ), Ring.add_choose_eq (p + b) (Commute.all _ _),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Ring.choose_natCast]
  simp_rw [he, mul_sum]
  rw [sum_comm]
  have hzero (j : ℕ) (hj : b < j) :
      (∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - v) a * Ring.choose v (b - a) *
        ((a.choose j : ℂ) * Ring.choose t (p + b - j))) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp ha; omega)]
    simp
  rw [← sum_subset (range_mono (by omega : b + 1 ≤ p + b + 1)) (by
    intro j hj hjb
    apply hzero
    have := mem_range.mp hj
    have : ¬ j < b + 1 := fun h => hjb (mem_range.mpr h)
    omega)]
  have hv := Ring.add_choose_eq b (Commute.all ((p + b : ℕ) - v) (t - p))
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  rw [show t + b - v = ((p + b : ℕ) - v) + (t - p) by push_cast; ring, hv, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ b := Nat.le_of_lt_succ (mem_range.mp hj)
  have hs : (∑ a ∈ range (b + 1), Ring.choose ((p + b : ℕ) - v) a * Ring.choose v (b - a) *
      ((a.choose j : ℂ) * Ring.choose t (p + b - j))) =
      Ring.choose t (p + b - j) *
        (∑ a ∈ range (b + 1), (a.choose j : ℂ) * Ring.choose ((p + b : ℕ) - v) a *
          Ring.choose v (b - a)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  rw [hs, weighted_vandermonde _ _ b j hj']
  rw [show ((p + b : ℕ) : ℂ) - v + v - j = ((p + b - j : ℕ) : ℂ) by
    rw [Nat.cast_sub (by omega)]; push_cast; ring, Ring.choose_natCast]
  have hc := Ring.choose_smul_choose t (n := p + b - j) (k := p) (by omega)
  rw [nsmul_eq_mul, show p + b - j - p = b - j by omega] at hc
  rw [← Nat.choose_symm (by omega : p ≤ p + b - j),
    show p + b - j - p = b - j by omega] at hc
  dsimp
  linear_combination Ring.choose ((p + b : ℕ) - v) j * hc
private lemma reindex_support (p q : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ b ∈ range (q + 1), ∑ i ∈ range (p + b + 1), f i b) =
      ∑ i ∈ range (p + q + 1), ∑ b ∈ Icc (i - p) q, f i b := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun x => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b, i⟩ h
    simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
    omega
  · rintro ⟨i, b⟩ h
    simp only [mem_sigma, mem_range, mem_Icc] at h ⊢
    omega
  · intro x hx
    rfl
  · intro x hx
    rfl
  · intro x hx
    rfl
private lemma basis_product (p b q : ℕ) (x z : ℂ) :
    Ring.choose (2 * x + z - q) p * Ring.choose (2 * x - 2 * q + b) b =
      ∑ i ∈ range (p + b + 1),
        (∑ a ∈ range (b + 1), Ring.choose ((p : ℂ) + b - q - z) a *
          Ring.choose ((q : ℂ) + z) (b - a) * Ring.choose ((a : ℂ) - q) (p + b - i)) *
            Ring.choose (2 * x + z) i := by
  have hs := shifted_product p b (2 * x + z - q) ((q : ℂ) + z)
  rw [show 2 * x + z - q + b - ((q : ℂ) + z) = 2 * x - 2 * q + b by ring] at hs
  rw [← hs]
  have he (a : ℕ) : Ring.choose (2 * x + z - q + a) (p + b) =
      ∑ i ∈ range (p + b + 1), Ring.choose (2 * x + z) i *
        Ring.choose ((a : ℂ) - q) (p + b - i) := by
    rw [show 2 * x + z - q + a = (2 * x + z) + ((a : ℂ) - q) by ring,
      Ring.add_choose_eq (p + b) (Commute.all _ _),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [he, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [show ((p + b : ℕ) : ℂ) - ((q : ℂ) + z) = (p : ℂ) + b - q - z by push_cast; ring]
  ring

private noncomputable def binomial_sum (m : ℕ) (w : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ b ∈ range (m + 1), w b * Ring.choose (s + b) b
private lemma binomial_sum_shift (m : ℕ) (w : ℕ → ℂ) (s : ℂ) :
    binomial_sum m w (s + 1) - binomial_sum m w s =
      ∑ b ∈ range m, w (b + 1) * Ring.choose (s + b + 1) b := by
  unfold binomial_sum
  rw [sum_range_succ', sum_range_succ']
  simp only [Nat.cast_zero, add_zero, Ring.choose_zero_right, mul_one]
  rw [show (∑ b ∈ range m, w (b + 1) * Ring.choose (s + 1 + ↑(b + 1)) (b + 1)) + w 0 -
      ((∑ b ∈ range m, w (b + 1) * Ring.choose (s + ↑(b + 1)) (b + 1)) + w 0) =
      (∑ b ∈ range m, w (b + 1) * Ring.choose (s + 1 + ↑(b + 1)) (b + 1)) -
      (∑ b ∈ range m, w (b + 1) * Ring.choose (s + ↑(b + 1)) (b + 1)) by ring,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro b hb
  rw [show s + 1 + ↑(b + 1) = (s + b + 1) + 1 by push_cast; ring,
    show s + ↑(b + 1) = s + b + 1 by push_cast; ring, Ring.choose_succ_succ]
  ring
private lemma binomial_sum_two_shift (m : ℕ) (w : ℕ → ℂ) (s : ℂ) (hm : 0 < m)
    (hw : w (m + 1) = 0) :
    binomial_sum m w (s + 2) - binomial_sum m w s =
      ∑ b ∈ range m, (2 * w (b + 1) - w (b + 2)) * Ring.choose (s + b + 2) b := by
  have h₁ := binomial_sum_shift m w (s + 1)
  have h₂ := binomial_sum_shift m w s
  have h₃ := binomial_sum_shift (m - 1) (fun b => w (b + 1)) (s + 1)
  simp only [binomial_sum, show m - 1 + 1 = m by omega] at h₃
  have he : (∑ b ∈ range (m - 1), w (b + 1 + 1) * Ring.choose (s + 1 + b + 1) b) =
      ∑ b ∈ range m, w (b + 2) * Ring.choose (s + b + 2) b := by
    rw [show m = m - 1 + 1 by omega, sum_range_succ]
    rw [show m - 1 + 2 = m + 1 by omega, hw, zero_mul, add_zero]
    apply sum_congr rfl
    intro b hb
    congr 2
    ring
  rw [he] at h₃
  have he₁ : (∑ b ∈ range m, w (b + 1) * Ring.choose (s + 1 + b + 1) b) =
      ∑ b ∈ range m, w (b + 1) * Ring.choose (s + b + 2) b := by
    apply sum_congr rfl
    intro b hb
    congr 2
    ring
  rw [he₁, show s + 1 + 1 = s + 2 by ring] at h₁
  rw [show s + 1 + 1 = s + 2 by ring] at h₃
  have he₃ : (∑ b ∈ range m, w (b + 1) * Ring.choose (s + 2 + b) b) =
      ∑ b ∈ range m, w (b + 1) * Ring.choose (s + b + 2) b := by
    apply sum_congr rfl
    intro b hb
    congr 2
    ring
  have he₂ : (∑ b ∈ range m, w (b + 1) * Ring.choose (s + 1 + b) b) =
      ∑ b ∈ range m, w (b + 1) * Ring.choose (s + b + 1) b := by
    apply sum_congr rfl
    intro b hb
    congr 2
    ring
  rw [he₃, he₂] at h₃
  simp_rw [sub_mul, mul_assoc]
  rw [sum_sub_distrib, ← mul_sum]
  linear_combination h₁ + h₂ - h₃
private noncomputable def doubled_choose_sum (q : ℕ) (x : ℂ) : ℂ :=
  binomial_sum q (fun b => 2 ^ b * ((2 * q - b).choose q : ℂ)) (2 * x - 2 * q)
private lemma doubled_choose_sum_step (q : ℕ) (x : ℂ) :
    doubled_choose_sum (q + 1) (x + 1) - doubled_choose_sum (q + 1) x =
      4 * doubled_choose_sum q x := by
  unfold doubled_choose_sum
  rw [show 2 * (x + 1) - 2 * ((q + 1 : ℕ) : ℂ) =
      (2 * x - 2 * ((q + 1 : ℕ) : ℂ)) + 2 by push_cast; ring]
  rw [binomial_sum_two_shift _ _ _ (by omega) (by
    rw [show 2 * (q + 1) - (q + 1 + 1) = q by omega]
    simp)]
  unfold binomial_sum
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  have hb' := mem_range.mp hb
  rw [show 2 * (q + 1) - (b + 1) = (2 * q - b) + 1 by omega,
    show 2 * (q + 1) - (b + 2) = 2 * q - b by omega,
    Nat.choose_succ_succ]
  push_cast
  rw [show 2 * x - 2 * ((q : ℂ) + 1) + b + 2 = 2 * x - 2 * q + b by ring]
  simp only [pow_succ]
  ring
private lemma doubled_choose_sum_zero (q : ℕ) : doubled_choose_sum (q + 1) 0 = 0 := by
  unfold doubled_choose_sum binomial_sum
  have he (b : ℕ) (hb : b ≤ q + 1) :
      2 ^ b * ((2 * (q + 1) - b).choose (q + 1) : ℂ) *
        Ring.choose (2 * 0 - 2 * ((q + 1 : ℕ) : ℂ) + b) b =
      (-2 : ℂ) ^ b * (((2 * q + 1).choose q : ℂ) * (q + 1).choose b +
        ((2 * q + 1).choose (q + 1) : ℂ) * q.choose b) := by
    rw [show 2 * 0 - 2 * ((q + 1 : ℕ) : ℂ) + b = -(2 * ((q + 1 : ℕ) : ℂ) - b) by ring,
      Ring.choose_neg]
    rw [show (2 * ((q + 1 : ℕ) : ℂ) - b) + b - 1 = ((2 * q + 1 : ℕ) : ℂ) by push_cast; ring,
      Ring.choose_natCast]
    simp only [Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast]
    push_cast
    rw [show 2 * (q + 1) - b = (2 * q + 1 - b) + 1 by omega, Nat.choose_succ_succ]
    have h₁ := Nat.choose_mul (n := 2 * q + 1) (k := 2 * q + 1 - b) (s := q) (by omega)
    rw [Nat.choose_symm (by omega : b ≤ 2 * q + 1),
      show 2 * q + 1 - q = q + 1 by omega,
      show 2 * q + 1 - b - q = q + 1 - b by omega,
      Nat.choose_symm hb] at h₁
    have h₂ : (2 * q + 1).choose b * (2 * q + 1 - b).choose (q + 1) =
        (2 * q + 1).choose (q + 1) * q.choose b := by
      by_cases hbq : b ≤ q
      · have h := Nat.choose_mul (n := 2 * q + 1) (k := 2 * q + 1 - b) (s := q + 1) (by omega)
        rw [Nat.choose_symm (by omega : b ≤ 2 * q + 1),
          show 2 * q + 1 - (q + 1) = q by omega,
          show 2 * q + 1 - b - (q + 1) = q - b by omega,
          Nat.choose_symm hbq] at h
        exact h
      · rw [Nat.choose_eq_zero_of_lt (by omega : q < b),
          Nat.choose_eq_zero_of_lt (by omega : 2 * q + 1 - b < q + 1)]
        simp
    have hc₁ := congrArg (fun n : ℕ => (n : ℂ)) h₁
    have hc₂ := congrArg (fun n : ℕ => (n : ℂ)) h₂
    push_cast at hc₁ hc₂ ⊢
    rw [show (-2 : ℂ) ^ b = 2 ^ b * (-1 : ℂ) ^ b by rw [← mul_pow]; congr 1; ring]
    linear_combination (2 : ℂ) ^ b * (-1 : ℂ) ^ b * (hc₁ + hc₂)
  have hs : (∑ b ∈ range (q + 1 + 1), 2 ^ b * ((2 * (q + 1) - b).choose (q + 1) : ℂ) *
      Ring.choose (2 * 0 - 2 * ((q + 1 : ℕ) : ℂ) + b) b) =
      ∑ b ∈ range (q + 1 + 1), (-2 : ℂ) ^ b *
        (((2 * q + 1).choose q : ℂ) * (q + 1).choose b +
          ((2 * q + 1).choose (q + 1) : ℂ) * q.choose b) := by
    apply sum_congr rfl
    intro b hb
    exact he b (Nat.le_of_lt_succ (mem_range.mp hb))
  rw [hs]
  have h₁ : (∑ b ∈ range (q + 1 + 1), (-2 : ℂ) ^ b * ((q + 1).choose b : ℂ)) =
      (-1 : ℂ) ^ (q + 1) := by
    simpa [show (-2 : ℂ) + 1 = -1 by ring] using (add_pow (-2 : ℂ) 1 (q + 1)).symm
  have h₂ : (∑ b ∈ range (q + 1 + 1), (-2 : ℂ) ^ b * (q.choose b : ℂ)) =
      (-1 : ℂ) ^ q := by
    rw [sum_range_succ]
    simp only [Nat.choose_eq_zero_of_lt (by omega : q < q + 1), Nat.cast_zero, mul_zero,
      add_zero]
    simpa [show (-2 : ℂ) + 1 = -1 by ring] using (add_pow (-2 : ℂ) 1 q).symm
  have hsum : (∑ b ∈ range (q + 1 + 1), (-2 : ℂ) ^ b *
      (((2 * q + 1).choose q : ℂ) * (q + 1).choose b +
        ((2 * q + 1).choose (q + 1) : ℂ) * q.choose b)) =
      ((2 * q + 1).choose q : ℂ) *
        (∑ b ∈ range (q + 1 + 1), (-2 : ℂ) ^ b * ((q + 1).choose b : ℂ)) +
      ((2 * q + 1).choose (q + 1) : ℂ) *
        (∑ b ∈ range (q + 1 + 1), (-2 : ℂ) ^ b * (q.choose b : ℂ)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    ring
  rw [hsum, h₁, h₂,
    ← Nat.choose_symm (by omega : q ≤ 2 * q + 1),
    show 2 * q + 1 - q = q + 1 by omega, pow_succ]
  ring
private lemma doubled_choose_sum_nat (q n : ℕ) :
    doubled_choose_sum q (n : ℂ) = (4 : ℂ) ^ q * (n.choose q : ℂ) := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero => simp [doubled_choose_sum, binomial_sum]
    | succ q => simp [doubled_choose_sum_zero]
  | succ n ih =>
    cases q with
    | zero => simp [doubled_choose_sum, binomial_sum]
    | succ q =>
      have h := doubled_choose_sum_step q (n : ℂ)
      rw [ih (q + 1), ih q] at h
      rw [Nat.choose_succ_succ]
      push_cast
      simp only [pow_succ]
      linear_combination h
private lemma doubled_choose_expansion (q : ℕ) (x : ℂ) :
    (∑ b ∈ range (q + 1), 2 ^ b * ((2 * q - b).choose q : ℂ) *
      Ring.choose (2 * x - 2 * q + b) b) = (4 : ℂ) ^ q * Ring.choose x q := by
  let P : Polynomial ℂ := ∑ b ∈ range (q + 1), Polynomial.C (2 ^ b * ((2 * q - b).choose q : ℂ)) *
    Ring.choose (2 * Polynomial.X - 2 * (q : Polynomial ℂ) + (b : Polynomial ℂ)) b
  let Q : Polynomial ℂ := Polynomial.C ((4 : ℂ) ^ q) * Ring.choose Polynomial.X q
  have hm (y : ℂ) (a : Polynomial ℂ) (n : ℕ) :
      Polynomial.eval y (Ring.choose a n) = Ring.choose (Polynomial.eval y a) n :=
    Ring.map_choose (Polynomial.evalRingHom y) a n
  have heP (y : ℂ) : Polynomial.eval y P = doubled_choose_sum q y := by
    change (Polynomial.evalRingHom y) P = doubled_choose_sum q y
    simp [P, doubled_choose_sum, binomial_sum, map_sum, Polynomial.coe_evalRingHom, hm]
  have heQ (y : ℂ) : Polynomial.eval y Q = (4 : ℂ) ^ q * Ring.choose y q := by
    simp [Q, hm]
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro y ⟨n, rfl⟩
    change Polynomial.eval (n : ℂ) P = Polynomial.eval (n : ℂ) Q
    rw [heP, heQ, Ring.choose_natCast, doubled_choose_sum_nat]
  have h := congrArg (Polynomial.eval x) hPQ
  simpa only [heP, heQ, doubled_choose_sum, binomial_sum] using h

/-- **Santos's expansion of a product of binomial coefficients.** For natural numbers $p$, $q$
and complex numbers $x$, $z$,
$$\binom{2x + z - q}{p} \binom{x}{q} = \sum_{i=0}^{p+q} \beta_i(p, q, z) \binom{2x + z}{i},$$
where $\beta_i(p, q, z)$ are Santos's coefficients and, for complex $w$ and natural $n$,
$\binom{w}{n} = w(w-1)\cdots(w-n+1)/n!$.

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6, Lemma 9 (`jis-2025-25.8.6-lem-9`). -/
public theorem choose_mul_choose_eq_sum_santosBeta (p q : ℕ) (x z : ℂ) :
    Ring.choose (2 * x + z - q) p * Ring.choose x q =
      ∑ i ∈ range (p + q + 1), santosBeta i p q z * Ring.choose (2 * x + z) i
    := by
  have hdup := doubled_choose_expansion q x
  have hpow : (4 : ℂ) ^ q = 2 ^ (2 * q) := by
    norm_num [pow_mul]
  calc
    _ = 1 / (2 : ℂ) ^ (2 * q) *
        (Ring.choose (2 * x + z - q) p *
          ∑ b ∈ range (q + 1), 2 ^ b * ((2 * q - b).choose q : ℂ) *
            Ring.choose (2 * x - 2 * q + b) b) := by
      rw [hdup, hpow]
      field_simp
    _ = 1 / (2 : ℂ) ^ (2 * q) *
        (∑ b ∈ range (q + 1), ∑ i ∈ range (p + b + 1),
          2 ^ b * ((2 * q - b).choose q : ℂ) *
            (∑ a ∈ range (b + 1), Ring.choose ((p : ℂ) + b - q - z) a *
              Ring.choose ((q : ℂ) + z) (b - a) * Ring.choose ((a : ℂ) - q) (p + b - i)) *
                Ring.choose (2 * x + z) i) := by
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      rw [show Ring.choose (2 * x + z - q) p *
          (2 ^ b * ((2 * q - b).choose q : ℂ) * Ring.choose (2 * x - 2 * q + b) b) =
          (2 ^ b * ((2 * q - b).choose q : ℂ)) *
            (Ring.choose (2 * x + z - q) p * Ring.choose (2 * x - 2 * q + b) b) by ring,
        basis_product, mul_sum]
      apply sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [reindex_support, mul_sum]
      apply sum_congr rfl
      intro i hi
      simp only [santosBeta, sum_mul, mul_sum]
      apply sum_congr rfl
      intro b hb
      apply sum_congr rfl
      intro a ha
      ring

end MetaMathlibExt
