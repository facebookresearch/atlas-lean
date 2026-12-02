/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven
public import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumJacobsthalMulTrib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# Convolution of Fibonacci step numbers whose orders differ by two

For natural numbers $m \ge 3$ and $n \ge 2$, the degree-$n$ convolution of the Fibonacci
$m$-step and $(m-2)$-step numbers is a Jacobsthal term plus a weighted sum of differences
of Fibonacci step numbers. The proof relates the three generating functions by splitting
the order-$m$ denominator at degree two, then compares coefficients.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, Theorem 19 (p. 13),
  Equation (26). <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.pdf#page=13>.
-/

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSubTwo

open Finset PowerSeries
open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

private theorem sum_X_pow_split_two (p : ℕ) :
    (∑ j ∈ Icc 1 (p + 2), (X : PowerSeries ℚ) ^ j) =
      X + X ^ 2 + X ^ 2 * ∑ j ∈ Icc 1 p, X ^ j := by
  induction p with
  | zero =>
    rw [show Icc 1 (0 + 2) = {1, 2} by decide, sum_insert (by decide), sum_singleton]
    simp
  | succ p ih =>
    rw [show p + 1 + 2 = p + 2 + 1 by omega, sum_Icc_succ_top (by omega : 1 ≤ p + 2 + 1),
      ih, sum_Icc_succ_top (by omega : 1 ≤ p + 1),
      show p + 2 + 1 = 2 + (p + 1) by omega, pow_add]
    ring

private theorem fibStepGF_mul_sub_two (p : ℕ) :
    fibStepGF (p + 2) * fibStepGF p =
      (PowerSeries.mk fun j => (jacobsthalSeq j : ℚ)) *
        (fibStepGF p - X ^ 2 * fibStepGF (p + 2)) := by
  let J : PowerSeries ℚ := PowerSeries.mk fun j => (jacobsthalSeq j : ℚ)
  let B : PowerSeries ℚ := 1 - ∑ j ∈ Icc 1 p, X ^ j
  have hj : (1 - X - 2 * X ^ 2) * J = X := jacobsthalSeries_denom
  have hb : B * fibStepGF p = X := one_sub_sum_X_pow_mul_fibStepGF p
  have ha := one_sub_sum_X_pow_mul_fibStepGF (p + 2)
  rw [sum_X_pow_split_two, show 1 - (X + X ^ 2 + X ^ 2 * ∑ j ∈ Icc 1 p, X ^ j) =
    (1 - X - 2 * X ^ 2) + X ^ 2 * B by
      dsimp only [B]
      ring] at ha
  have hc :
      (1 - X - 2 * X ^ 2) * fibStepGF (p + 2) = X - X ^ 2 * B * fibStepGF (p + 2) := by
    rw [add_mul, ← eq_sub_iff_add_eq] at ha
    exact ha
  apply X_mul_cancel
  calc
    X * (fibStepGF (p + 2) * fibStepGF p) =
        ((1 - X - 2 * X ^ 2) * J) * (fibStepGF (p + 2) * fibStepGF p) :=
      congrArg (fun z => z * (fibStepGF (p + 2) * fibStepGF p)) hj.symm
    _ = J * (((1 - X - 2 * X ^ 2) * fibStepGF (p + 2)) * fibStepGF p) := by ring
    _ = J * (X * fibStepGF p - X ^ 2 * fibStepGF (p + 2) * (B * fibStepGF p)) := by rw [hc]; ring
    _ = X * (J * (fibStepGF p - X ^ 2 * fibStepGF (p + 2))) := by rw [hb]; ring

-- A pair summing to n is determined by its first part, which ranges from 0 to n.
private theorem compProdSum_pair_eq (m p n : ℕ) :
    compProdSum (fun j k => fibStep ((![m, p] : Fin 2 → ℕ) j) k) n =
      ∑ j ∈ range (n + 1), fibStep m j * fibStep p (n - j) := by
  rw [compProdSum]
  symm
  apply sum_bij (fun j hj => ![⟨j, mem_range.mp hj⟩, ⟨n - j, by omega⟩])
  · intro j hj
    simp only [mem_filter, mem_univ, true_and, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have := mem_range.mp hj
    omega
  · intro j _ k _ h
    have h₀ := congrArg (fun v : Fin 2 → Fin (n + 1) => (v 0).val) h
    simpa only [Matrix.cons_val_zero] using h₀
  · intro v hv
    have hv' : (v 0).val + (v 1).val = n := by simpa [Fin.sum_univ_two] using hv
    refine ⟨(v 0).val, mem_range.mpr (v 0).isLt, ?_⟩
    funext i
    fin_cases i
    · exact Fin.ext rfl
    · apply Fin.ext
      change n - (v 0).val = (v 1).val
      omega
  · intro j hj
    simp [Fin.prod_univ_two]

/-- **Convolution of the $m$-step and $(m-2)$-step Fibonacci numbers via Jacobsthal numbers.**
Write $F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each
later term is the sum of the $m$ terms before it, terms at negative indices being $0$), and $J_n$
for the Jacobsthal numbers ($J_0 = 0$, $J_1 = 1$, $J_{n+2} = J_{n+1} + 2 J_n$). For all natural
numbers $m \ge 3$ and $n \ge 2$,
$$\sum_{j=0}^{n} F^{(m)}_j F^{(m-2)}_{n-j} =
J_{n-1} + \sum_{j=0}^{n-2} J_j \bigl(F^{(m-2)}_{n-j} - F^{(m)}_{n-2-j}\bigr).$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 19. -/
public theorem sum_fibStep_mul_sub_two (m n : ℕ) (hm : 3 ≤ m)
    (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
        fibStep m j * fibStep (m - 2) (n - j) =
      jacobsthalSeq (n - 1) +
        ∑ j ∈ Finset.range (n - 1), jacobsthalSeq j *
          (fibStep (m - 2) (n - j) - fibStep m (n - 2 - j)) := by
  have hcast := cast_compProdSum_fibStep (![m, m - 2] : Fin 2 → ℕ) n
  rw [compProdSum_pair_eq, Fin.prod_univ_two] at hcast
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcast
  have hg := fibStepGF_mul_sub_two (m - 2)
  rw [show m - 2 + 2 = m by omega] at hg
  have h := congrArg (coeff n (R := ℚ)) hg
  rw [← hcast] at h
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [coeff_mk, map_sub, coeff_X_pow_mul_fibStepGF] at h
  have hcoeff (s t : ℕ) : coeff t (fibStepGF s) = (fibStep s t : ℚ) := by
    simpa only [pow_zero, one_mul, Nat.sub_zero] using coeff_X_pow_mul_fibStepGF s 0 t
  simp only [hcoeff, Nat.sub_sub] at h
  have hzero (s : ℕ) : (fibStep s 0 : ℚ) = 0 := by
    simpa using (coeff_X_pow_mul_fibStepGF s 1 0).symm
  have hone : (fibStep (m - 2) 1 : ℚ) = 1 := by
    have h₁ := congrArg (coeff 1 (R := ℚ)) (one_sub_sum_X_pow_mul_fibStepGF (m - 2))
    simp only [sub_mul, one_mul, sum_mul, map_sub, map_sum, coeff_X_pow_mul_fibStepGF,
      hcoeff, coeff_X, ↓reduceIte] at h₁
    have hsum : ∑ j ∈ Icc 1 (m - 2), (fibStep (m - 2) (1 - j) : ℚ) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [Nat.sub_eq_zero_of_le (mem_Icc.mp hj).1, hzero]
    simpa only [hsum, sub_zero] using h₁
  have hsub : n - 1 + 1 = n := by omega
  have hsplit (f : ℕ → ℚ) : ∑ j ∈ range (n + 1), f j =
      (∑ j ∈ range (n - 1), f j) + f (n - 1) + f n := by
    rw [sum_range_succ _ n, ← sum_range_succ _ (n - 1), hsub]
  rw [hsplit] at h
  have hshift : n - (n - 1 + 2) = 0 := by omega
  have hprev : n - (n - 1) = 1 := by omega
  simp only [Nat.sub_self, Nat.sub_eq_zero_of_le (Nat.le_add_right n 2), hshift, hprev,
    hzero, hone, sub_zero, mul_zero, add_zero, mul_one] at h
  apply Int.cast_injective (α := ℚ)
  push_cast at h ⊢
  rw [h, add_comm]
  congr 1
  exact sum_congr rfl fun j _ => by rw [Nat.sub_sub, add_comm j 2]

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSubTwo
