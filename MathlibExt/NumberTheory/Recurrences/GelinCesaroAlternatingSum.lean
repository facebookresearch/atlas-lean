/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Fib.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The alternating Gelin–Cesàro sum

For a real sequence on the integers satisfying `W (j + 2) = p * W (j + 1) + W j`,
the quadratic expression in two consecutive terms changes sign at each step. This gives
an algebraic proof of the derivative identity, including when `p = 0`. Where the required
denominators are nonzero, the identity splits the Gelin–Cesàro summand into consecutive
boundary terms, which telescope after multiplying by the alternating sign. Setting `p = 1`
and shifting by two gives the finite Fibonacci and Lucas identities: the four factors in each
denominator combine into a quartic, and odd Fibonacci doubling gives the three boundary ratios.

For two real sequences satisfying the Fibonacci recurrence at every integer index, the
four-term mixed Gelin–Cesàro identity holds at every pair of integer indices `k` and `r`,
even when either sequence is identically zero. The proof polarizes the same sign-changing
quadratic expression: the two factors of the correction change sign together, so their
product is independent of `k`.

## References

- Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of Integer
  Sequences 27 (2024), Article 24.6.2, pp. 1–57, Proposition 9, equation (61), p. 21,
  Proposition 11, p. 22, and Proposition 42, p. 45.
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Adegoke/adegoke12.pdf
- A. F. Horadam and A. G. Shannon, *Generalization of identities of Catalan and others*,
  Portugaliae Mathematica 44 (1987), pp. 137–148, identity (2.5) with $Q = -1$.
  This is the Gelin–Cesàro identity underlying Adegoke's derivative form.
- Adegoke's Section 5.2.1 (p. 43) cites S. Vajda, *Fibonacci and Lucas Numbers, and the
  Golden Section: Theory and Applications*, Dover Press, 2008, Identity 28, for the
  underlying gibonacci Cassini identity. The two-sequence proof reuses the local
  `generalized_fibonacci_gelin_cesaro_alternating_sum.signed_seed`.
-/

namespace MetaMathlibExt
namespace generalized_fibonacci_gelin_cesaro_alternating_sum

variable {W : ℤ → ℝ} {p : ℝ}

/-- The signed quadratic expression in the seeds can be evaluated at any integer index. -/
private theorem signed_seed (hW : ∀ j : ℤ, W (j + 2) = p * W (j + 1) + W j) (t : ℤ) :
    (-1 : ℝ) ^ t * (p * W 0 * W 1 + W 0 ^ 2 - W 1 ^ 2) =
      p * W t * W (t + 1) + W t ^ 2 - W (t + 1) ^ 2 := by
  let Q (i : ℤ) := p * W i * W (i + 1) + W i ^ 2 - W (i + 1) ^ 2
  have step (i : ℤ) : Q (i + 1) = -Q i := by
    dsimp [Q]
    rw [show i + 1 + 1 = i + 2 by omega, hW]
    ring
  have shift (i : ℤ) :
      ((-1 : ℝ) ^ (i + 1) * Q 0 = Q (i + 1)) ↔ ((-1 : ℝ) ^ i * Q 0 = Q i) := by
    rw [step, zpow_add_one₀ (by norm_num), mul_neg_one, neg_mul, neg_inj]
  change (-1 : ℝ) ^ t * Q 0 = Q t
  induction t with
  | zero => simp
  | succ i ih => exact (shift i).2 ih
  | pred i ih => exact (shift (-i - 1)).1 (by simpa using ih)

end generalized_fibonacci_gelin_cesaro_alternating_sum

open generalized_fibonacci_gelin_cesaro_alternating_sum in
/-- **Derivative form of the Gelin–Cesàro identity for generalized Fibonacci sequences.** Let
$p$ be a real number, let $W : \mathbb{Z} \to \mathbb{R}$ satisfy $W_{j+2} = p W_{j+1} + W_j$
for every integer $j$, and put $\gamma_W = (p W_0 W_1 + W_0^2 - W_1^2)(p^2 - 1)$. Then for every
integer $k$,

$$
(W_{k-1} + W_{k-3}) W_{k-1} W_{k+1} W_{k+2} + W_{k-2} (W_k + W_{k-2}) W_{k+1} W_{k+2} +
W_{k-2} W_{k-1} (W_k + W_{k+2}) W_{k+2} + W_{k-2} W_{k-1} W_{k+1} (W_{k+3} + W_{k+1}) =
2 W_k (W_{k+1} + W_{k-1}) \bigl(2 W_k^2 + (-1)^k \gamma_W\bigr).
$$

This is the derivative form of the Horadam–Shannon Gelin–Cesàro identity. The paper's standing
assumption $p \ne 0$ is not needed.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 9
(`jis-2024-24.6.2-prop-9`). -/
public theorem generalized_fibonacci_gelin_cesaro_derivative
    (W : ℤ → ℝ) (p : ℝ) (hW : ∀ j : ℤ, W (j + 2) = p * W (j + 1) + W j) (k : ℤ) :
    (W (k - 1) + W (k - 3)) * W (k - 1) * W (k + 1) * W (k + 2) +
        W (k - 2) * (W k + W (k - 2)) * W (k + 1) * W (k + 2) +
        W (k - 2) * W (k - 1) * (W k + W (k + 2)) * W (k + 2) +
        W (k - 2) * W (k - 1) * W (k + 1) * (W (k + 3) + W (k + 1)) =
      2 * W k * (W (k + 1) + W (k - 1)) *
        (2 * W k ^ 2 + (-1 : ℝ) ^ k *
          ((p * W 0 * W 1 + W 0 ^ 2 - W 1 ^ 2) * (p ^ 2 - 1))) := by
  have back (i : ℤ) : W (i - 1) = W (i + 1) - p * W i := by
    rw [eq_sub_iff_add_eq, add_comm]
    simpa only [sub_add_cancel, show i - 1 + 2 = i + 1 by omega] using (hW (i - 1)).symm
  rw [← mul_assoc ((-1 : ℝ) ^ k), signed_seed hW]
  -- Express all neighbors in terms of the adjacent pair at `k` and `k + 1`.
  rw [show k - 3 = (k - 2) - 1 by omega, back (k - 2),
    show k - 2 + 1 = k - 1 by omega, show k - 2 = (k - 1) - 1 by omega, back (k - 1),
    sub_add_cancel, back k, show k + 3 = (k + 1) + 2 by omega, hW (k + 1),
    show k + 1 + 1 = k + 2 by omega, hW k]
  ring

namespace generalized_fibonacci_gelin_cesaro_alternating_sum

variable {W : ℤ → ℝ} {p : ℝ}

/-- The two boundary ratios at a common shift. -/
private noncomputable def boundary (W : ℤ → ℝ) (t : ℤ) : ℝ :=
  (W t + W (t - 2)) / W (t - 1) + (W (t + 3) + W (t + 1)) / W (t + 2)

/-- Splitting the unsigned summand at index `t` into two consecutive boundary terms. -/
private theorem split_summand (hW : ∀ j : ℤ, W (j + 2) = p * W (j + 1) + W j) (t : ℤ)
    (hden : W (t - 2) * W (t - 1) * W (t + 1) * W (t + 2) ≠ 0) :
    2 * W t * (W (t + 1) + W (t - 1)) *
        (2 * W t ^ 2 + (-1 : ℝ) ^ t *
          ((p * W 0 * W 1 + W 0 ^ 2 - W 1 ^ 2) * (p ^ 2 - 1))) /
        (W (t - 2) * W (t - 1) * W (t + 1) * W (t + 2)) =
      boundary W (t - 1) + boundary W t := by
  rw [← generalized_fibonacci_gelin_cesaro_derivative W p hW t]
  simp only [boundary, sub_add_cancel, show t - 1 - 2 = t - 3 by omega,
    show t - 1 - 1 = t - 2 by omega, show t - 1 + 3 = t + 2 by omega,
    show t - 1 + 2 = t + 1 by omega]
  simp only [mul_ne_zero_iff] at hden
  obtain ⟨⟨⟨hm₂, hm₁⟩, hp₁⟩, hp₂⟩ := hden
  field_simp [hm₂, hm₁, hp₁, hp₂]
  ring

end generalized_fibonacci_gelin_cesaro_alternating_sum

open generalized_fibonacci_gelin_cesaro_alternating_sum in
/-- **Alternating Gelin–Cesàro sum for generalized Fibonacci sequences.** Let $p$ be a real
number, let $W : \mathbb{Z} \to \mathbb{R}$ satisfy $W_{j+2} = p W_{j+1} + W_j$ for every integer
$j$, and put $\gamma_W = (p W_0 W_1 + W_0^2 - W_1^2)(p^2 - 1)$. Let $n \ge 0$ and $k$ be
integers such that $W_{j+k-2} W_{j+k-1} W_{j+k+1} W_{j+k+2} \ne 0$ for $1 \le j \le n$ and
$W_{n+k-1}$, $W_{k-1}$, $W_{n+k+2}$, $W_{k+2}$ are nonzero. Then

$$
\sum_{j=1}^{n} \frac{(-1)^{j-1} \cdot 2 W_{j+k} (W_{j+k+1} + W_{j+k-1})
\bigl(2 W_{j+k}^2 + (-1)^{j+k} \gamma_W\bigr)}{W_{j+k-2} W_{j+k-1} W_{j+k+1} W_{j+k+2}} =
(-1)^{n+1} \frac{W_{n+k} + W_{n+k-2}}{W_{n+k-1}} + \frac{W_k + W_{k-2}}{W_{k-1}} +
(-1)^{n+1} \frac{W_{n+k+3} + W_{n+k+1}}{W_{n+k+2}} + \frac{W_{k+3} + W_{k+1}}{W_{k+2}}.
$$

The paper's standing assumption $p \ne 0$ is not needed.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 11
(`jis-2024-24.6.2-prop-11`). -/
public theorem generalized_fibonacci_gelin_cesaro_alternating_sum
    (W : ℤ → ℝ) (p : ℝ) (hW : ∀ j : ℤ, W (j + 2) = p * W (j + 1) + W j)
    (n : ℕ) (k : ℤ)
    (hden : ∀ j ∈ Finset.Icc 1 n,
      W (j + k - 2) * W (j + k - 1) * W (j + k + 1) * W (j + k + 2) ≠ 0)
    (h₁ : W (n + k - 1) ≠ 0) (h₂ : W (k - 1) ≠ 0) (h₃ : W (n + k + 2) ≠ 0)
    (h₄ : W (k + 2) ≠ 0) :
    ∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j - 1) * 2 * W (j + k) *
          (W (j + k + 1) + W (j + k - 1)) *
          (2 * W (j + k) ^ 2 + (-1 : ℝ) ^ ((j : ℤ) + k) *
            ((p * W 0 * W 1 + W 0 ^ 2 - W 1 ^ 2) * (p ^ 2 - 1))) /
          (W (j + k - 2) * W (j + k - 1) * W (j + k + 1) * W (j + k + 2)) =
      (-1 : ℝ) ^ (n + 1) * (W (n + k) + W (n + k - 2)) / W (n + k - 1) +
        (W k + W (k - 2)) / W (k - 1) +
        (-1 : ℝ) ^ (n + 1) * (W (n + k + 3) + W (n + k + 1)) / W (n + k + 2) +
        (W (k + 3) + W (k + 1)) / W (k + 2) := by
  let B (j : ℕ) := (-1 : ℝ) ^ j * boundary W (j + k)
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  calc
    _ = ∑ j ∈ Finset.range n, (B j - B (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Nat.add_comm 1 j, Nat.add_sub_cancel]
      have hj' : j + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩
      have h := split_summand hW ((j + 1 : ℕ) + k) (hden _ hj')
      conv_rhs at h => rw [show ((j + 1 : ℕ) : ℤ) + k - 1 = j + k by omega]
      dsimp only [B]
      rw [pow_succ (-1 : ℝ) j, mul_neg_one, neg_mul, sub_neg_eq_add, ← mul_add, ← h]
      ring
    _ = B 0 - B n := Finset.sum_range_sub' B n
    _ = _ := by
      simp only [B, boundary, pow_zero, Nat.cast_zero, zero_add, one_mul, pow_succ]
      field_simp [h₁, h₂, h₃, h₄]
      ring

open generalized_fibonacci_gelin_cesaro_alternating_sum in
/-- **Two-sequence Gelin–Cesàro derivative identity for gibonacci sequences.** Let
$G, H : \mathbb{Z} \to \mathbb{R}$, written $j \mapsto G_j$ and $j \mapsto H_j$, satisfy
$G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$, and put
$e_G = G_0^2 - G_1^2 + G_0 G_1$. Then for all integers $k$ and $r$,
$$
H_{k+r-2} G_{k-1} G_{k+1} G_{k+2} + G_{k-2} H_{k+r-1} G_{k+1} G_{k+2} +
G_{k-2} G_{k-1} H_{k+r+1} G_{k+2} + G_{k-2} G_{k-1} G_{k+1} H_{k+r+2} =
4 H_{k+r} G_k^3 - 2 e_G G_0 (H_{r+2} + H_r) + 2 e_G G_1 (H_{r+1} + H_{r-1}).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 42
(`jis-2024-24.6.2-prop-42`). -/
public theorem gibonacci_gelin_cesaro_two_sequence
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (k r : ℤ) :
    H (k + r - 2) * G (k - 1) * G (k + 1) * G (k + 2) +
        G (k - 2) * H (k + r - 1) * G (k + 1) * G (k + 2) +
        G (k - 2) * G (k - 1) * H (k + r + 1) * G (k + 2) +
        G (k - 2) * G (k - 1) * G (k + 1) * H (k + r + 2) =
      4 * H (k + r) * G k ^ 3 -
        2 * (G 0 ^ 2 - G 1 ^ 2 + G 0 * G 1) * G 0 * (H (r + 2) + H r) +
        2 * (G 0 ^ 2 - G 1 ^ 2 + G 0 * G 1) * G 1 * (H (r + 1) + H (r - 1)) := by
  let J (i : ℤ) := H (i + r)
  let S (i : ℤ) := G i + J i
  have hJ (i : ℤ) : J (i + 2) = J (i + 1) + J i := by
    simpa only [J, add_right_comm i _ r] using hH (i + r)
  have hS (i : ℤ) : S (i + 2) = S (i + 1) + S i := by
    dsimp only [S]
    rw [hG i, hJ i]
    ring
  let Q (W : ℤ → ℝ) (i : ℤ) := W i * W (i + 1) + W i ^ 2 - W (i + 1) ^ 2
  -- The cross term is the polarization of the sign-changing quadratic expression.
  let B (i : ℤ) := Q S i - Q G i - Q J i
  have sign (W : ℤ → ℝ) (hW : ∀ i : ℤ, W (i + 2) = W (i + 1) + W i) :
      Q W k = (-1 : ℝ) ^ k * Q W 0 := by
    simpa only [Q, one_mul, zero_add] using
      (signed_seed (p := 1) (by simpa only [one_mul] using hW) k).symm
  have hB : B k = (-1 : ℝ) ^ k * B 0 := by
    dsimp only [B]
    rw [sign S hS, sign G hG, sign J hJ]
    ring
  have hprod : Q G k * B k = Q G 0 * B 0 := by
    rw [sign G hG, hB]
    calc
      _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (Q G 0 * B 0) := by ring
      _ = _ := by rw [← mul_zpow]; norm_num
  have back (W : ℤ → ℝ) (hW : ∀ i : ℤ, W (i + 2) = W (i + 1) + W i) (i : ℤ) :
      W (i - 1) = W (i + 1) - W i ∧ W (i - 2) = 2 * W i - W (i + 1) := by
    have h₁ : W (i + 1) = W i + W (i - 1) := by
      simpa only [sub_add_cancel, show i - 1 + 2 = i + 1 by omega] using hW (i - 1)
    have h₂ : W i = W (i - 1) + W (i - 2) := by
      simpa only [sub_add_cancel, show i - 2 + 1 = i - 1 by omega] using hW (i - 2)
    have hprev : W (i - 1) = W (i + 1) - W i := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact h₁.symm
    refine ⟨hprev, ?_⟩
    calc
      _ = W i - W (i - 1) := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact h₂.symm
      _ = _ := by rw [hprev]; ring
  calc
    _ = 4 * H (k + r) * G k ^ 3 - 2 * (Q G k * B k) := by
      obtain ⟨hg₁, hg₂⟩ := back G hG k
      obtain ⟨hh₁, hh₂⟩ := back H hH (k + r)
      dsimp only [B, Q, S, J]
      rw [hg₁, hg₂, hh₁, hh₂, hG k, hH (k + r), show k + 1 + r = k + r + 1 by omega]
      ring
    _ = _ := by
      rw [hprod]
      simp only [B, Q, S, J, zero_add, hH r, (back H hH r).1]
      ring_nf

namespace GelinCesaroFinite

private noncomputable def fibR (i : ℤ) : ℝ := Int.fib i

private noncomputable def lucasR (i : ℤ) : ℝ := fibR (i - 1) + fibR (i + 1)

private theorem fibR_nat (i : ℕ) : fibR i = Nat.fib i := by
  simp only [fibR, Int.fib_natCast, Int.cast_natCast]

private theorem lucasR_nat (i : ℕ) : lucasR i = lucasNumber i := by
  cases i with
  | zero => norm_num [lucasR, fibR, lucasNumber_zero]
  | succ i =>
    rw [lucasR, show (↑(i + 1) : ℤ) - 1 = (i : ℤ) by omega,
      show (↑(i + 1) : ℤ) + 1 = (↑(i + 2) : ℤ) by omega, fibR_nat, fibR_nat,
      lucasNumber_add_one_eq_fib_add_fib, Nat.cast_add]

private theorem fibR_rec (i : ℤ) : fibR (i + 2) = fibR (i + 1) + fibR i := by
  simpa only [fibR, Int.cast_add] using
    congrArg (fun a : ℤ => (a : ℝ)) ((Int.fib_add_two i).trans (add_comm _ _))

private theorem lucasR_rec (i : ℤ) : lucasR (i + 2) = lucasR (i + 1) + lucasR i := by
  dsimp only [lucasR]
  rw [show i + 2 - 1 = i + 1 by omega, add_sub_cancel_right,
    show i + 2 + 1 = i + 1 + 2 by omega, fibR_rec (i + 1)]
  have h := fibR_rec (i - 1)
  rw [show i - 1 + 2 = i + 1 by omega, sub_add_cancel] at h
  linear_combination h

private theorem recurrence_prev
    (W : ℤ → ℝ) (hW : ∀ i, W (i + 2) = W (i + 1) + W i) (i : ℤ) :
    W (i - 1) = W (i + 1) - W i := by
  have h := hW (i - 1)
  rw [show i - 1 + 2 = i + 1 by omega, sub_add_cancel] at h
  linear_combination -h

private theorem lucasR_as_fib (i : ℤ) : lucasR i = 2 * fibR (i + 1) - fibR i := by
  rw [lucasR, recurrence_prev fibR fibR_rec]
  ring

private theorem lucasR_next (i : ℤ) : lucasR (i + 1) = 2 * fibR i + fibR (i + 1) := by
  rw [lucasR, add_sub_cancel_right, show i + 1 + 1 = i + 2 by omega, fibR_rec]
  ring

private theorem fibR_double (i : ℤ) : fibR (2 * i) = fibR i * lucasR i := by
  rw [lucasR_as_fib]
  dsimp only [fibR]
  exact_mod_cast Int.fib_two_mul i

private theorem lucasR_neighbors (i : ℤ) : lucasR (i + 1) + lucasR (i - 1) = 5 * fibR i := by
  rw [recurrence_prev lucasR lucasR_rec, lucasR_as_fib i, lucasR_next]
  ring

private theorem fibR_odd (i : ℤ) : fibR i ^ 2 + fibR (i + 1) ^ 2 = fibR (2 * i + 1) := by
  dsimp only [fibR]
  have h := (Int.fib_two_mul_add_one i).symm
  rw [add_comm (Int.fib (i + 1) ^ 2) (Int.fib i ^ 2)] at h
  exact_mod_cast h

private theorem lucasR_odd (i : ℤ) : lucasR i ^ 2 + lucasR (i + 1) ^ 2 = 5 * fibR (2 * i + 1) := by
  rw [lucasR_as_fib i, lucasR_next i, ← fibR_odd i]
  ring

private theorem fibR_ne_zero (i : ℤ) (hi : 0 < i) : fibR i ≠ 0 := by
  change (Int.fib i : ℝ) ≠ 0
  exact_mod_cast (Int.fib_eq_zero.not.mpr (ne_of_gt hi))

private theorem lucasR_ne_zero (i : ℤ) (hi : 0 < i) : lucasR i ≠ 0 := by
  have h₀ : 0 ≤ Int.fib (i - 1) := by
    rw [Int.fib_of_nonneg (n := i - 1) (by omega)]
    exact Int.natCast_nonneg _
  have h₁ : 0 < Int.fib (i + 1) := by
    rw [Int.fib_of_nonneg (n := i + 1) (by omega)]
    exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < (i + 1).toNat)
  dsimp only [lucasR, fibR]
  exact ne_of_gt (add_pos_of_nonneg_of_pos (by exact_mod_cast h₀) (by exact_mod_cast h₁))

open generalized_fibonacci_gelin_cesaro_alternating_sum in
private theorem quartic (W : ℤ → ℝ) (hW : ∀ i, W (i + 2) = W (i + 1) + W i)
    (j : ℤ) :
    W j * W (j + 1) * W (j + 3) * W (j + 4) =
      W (j + 2) ^ 4 - (W 0 * W 1 + W 0 ^ 2 - W 1 ^ 2) ^ 2 := by
  have hseed := signed_seed (W := W) (p := 1) (by simpa only [one_mul] using hW) j
  simp only [one_mul] at hseed
  have hsign : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
    rw [pow_two, ← mul_zpow]
    norm_num
  calc
    _ = W (j + 2) ^ 4 - (W j * W (j + 1) + W j ^ 2 - W (j + 1) ^ 2) ^ 2 := by
      rw [show j + 4 = j + 2 + 2 by omega, hW (j + 2), show j + 2 + 1 = j + 3 by omega,
        show j + 3 = j + 1 + 2 by omega, hW (j + 1), show j + 1 + 1 = j + 2 by omega, hW j]
      ring
    _ = _ := by rw [← hseed, mul_pow, hsign, one_mul]

private noncomputable def ratio (W : ℤ → ℝ) (i : ℤ) : ℝ :=
  fibR (2 * i + 1) / (W i * W (i + 1))

private noncomputable def brackets (W : ℤ → ℝ) (i : ℤ) : ℝ :=
  ratio W (i + 1) - ratio W (i + 2) + ratio W (i + 3)

private theorem scaled_ratio (W : ℤ → ℝ) (s : ℝ)
    (hodd : ∀ i, W i ^ 2 + W (i + 1) ^ 2 = s * fibR (2 * i + 1))
    (i : ℤ) (h₁ : W i ≠ 0) (h₂ : W (i + 1) ≠ 0) :
    s * ratio W i = W i / W (i + 1) + W (i + 1) / W i := by
  rw [ratio, ← mul_div_assoc, ← hodd i]
  field_simp [h₁, h₂]

open generalized_fibonacci_gelin_cesaro_alternating_sum in
private theorem scaled_boundary (W : ℤ → ℝ) (s : ℝ)
    (hW : ∀ i, W (i + 2) = W (i + 1) + W i)
    (hpos : ∀ i, 0 < i → W i ≠ 0)
    (hodd : ∀ i, W i ^ 2 + W (i + 1) ^ 2 = s * fibR (2 * i + 1)) (n : ℕ) :
    boundary W ((n : ℤ) + 2) = 2 * (s * brackets W n) := by
  let i : ℤ := n
  have h₁ : W (i + 1) ≠ 0 := hpos _ (by dsimp [i]; omega)
  have h₂ : W (i + 2) ≠ 0 := hpos _ (by dsimp [i]; omega)
  have h₃ : W (i + 3) ≠ 0 := hpos _ (by dsimp [i]; omega)
  have h₄ : W (i + 4) ≠ 0 := hpos _ (by dsimp [i]; omega)
  change boundary W (i + 2) = 2 * (s * brackets W i)
  rw [boundary, add_sub_cancel_right, show i + 2 - 1 = i + 1 by omega,
    show i + 2 + 3 = i + 3 + 2 by omega, hW (i + 3),
    show i + 3 + 1 = i + 4 by omega, show i + 2 + 1 = i + 3 by omega,
    show i + 2 + 2 = i + 4 by omega]
  have hback : W i = W (i + 2) - W (i + 1) := by linear_combination -(hW i)
  calc
    _ = 2 * (W (i + 2) / W (i + 1) + W (i + 3) / W (i + 4)) := by
      rw [hback]
      field_simp [h₁, h₄]
      ring
    _ = _ := by
      have h₁₂ : W (i + 1 + 1) ≠ 0 := by simpa only [show i + 1 + 1 = i + 2 by omega] using h₂
      have h₂₃ : W (i + 2 + 1) ≠ 0 := by simpa only [show i + 2 + 1 = i + 3 by omega] using h₃
      have h₃₄ : W (i + 3 + 1) ≠ 0 := by simpa only [show i + 3 + 1 = i + 4 by omega] using h₄
      rw [brackets, mul_add s, mul_sub s, scaled_ratio W s hodd (i + 1) h₁ h₁₂,
        scaled_ratio W s hodd (i + 2) h₂ h₂₃, scaled_ratio W s hodd (i + 3) h₃ h₃₄]
      simp only [show i + 1 + 1 = i + 2 by omega, show i + 2 + 1 = i + 3 by omega,
        show i + 3 + 1 = i + 4 by omega]
      field_simp [h₁, h₂, h₃, h₄]
      rw [show i + 4 = i + 2 + 2 by omega, hW (i + 2),
        show i + 2 + 1 = i + 3 by omega, show i + 3 = i + 1 + 2 by omega,
        hW (i + 1), show i + 1 + 1 = i + 2 by omega]
      ring

open generalized_fibonacci_gelin_cesaro_alternating_sum in
private theorem specialization (W : ℤ → ℝ) (s δ a : ℝ) (hs : s ≠ 0)
    (hW : ∀ i, W (i + 2) = W (i + 1) + W i)
    (hpos : ∀ i, 0 < i → W i ≠ 0)
    (hodd : ∀ i, W i ^ 2 + W (i + 1) ^ 2 = s * fibR (2 * i + 1))
    (heven : ∀ i, W i * (W (i + 1) + W (i - 1)) = s * fibR (2 * i))
    (hseed : (W 0 * W 1 + W 0 ^ 2 - W 1 ^ 2) ^ 2 = δ)
    (hbase : boundary W 2 = 4 * s * a) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j - 1) * W ((j : ℤ) + 2) ^ 2 *
          fibR (2 * (j : ℤ) + 4) / (W ((j : ℤ) + 2) ^ 4 - δ) =
      a + (-1 : ℝ) ^ (n + 1) / 2 * brackets W n := by
  have hden (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
      W ((j : ℤ) + 2 - 2) * W ((j : ℤ) + 2 - 1) * W ((j : ℤ) + 2 + 1) *
        W ((j : ℤ) + 2 + 2) ≠ 0 := by
    have hj₁ := (Finset.mem_Icc.mp hj).1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hpos _ (by omega)) (hpos _ (by omega)))
      (hpos _ (by omega))) (hpos _ (by omega))
  have h := generalized_fibonacci_gelin_cesaro_alternating_sum W 1
    (by simpa only [one_mul] using hW) n 2 hden
    (hpos _ (by omega)) (hpos _ (by omega)) (hpos _ (by omega)) (hpos _ (by omega))
  simp only [one_pow, sub_self, mul_zero, add_zero] at h
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hs)
  rw [Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j - 1) * 2 * W ((j : ℤ) + 2) *
          (W ((j : ℤ) + 2 + 1) + W ((j : ℤ) + 2 - 1)) * (2 * W ((j : ℤ) + 2) ^ 2) /
          (W ((j : ℤ) + 2 - 2) * W ((j : ℤ) + 2 - 1) * W ((j : ℤ) + 2 + 1) *
            W ((j : ℤ) + 2 + 2)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_div_assoc, add_sub_cancel_right, show (j : ℤ) + 2 - 1 = (j : ℤ) + 1 by omega,
        show (j : ℤ) + 2 + 1 = (j : ℤ) + 3 by omega,
        show (j : ℤ) + 2 + 2 = (j : ℤ) + 4 by omega, quartic W hW, hseed]
      congr 1
      have hd := heven ((j : ℤ) + 2)
      rw [show (j : ℤ) + 2 + 1 = (j : ℤ) + 3 by omega,
        show (j : ℤ) + 2 - 1 = (j : ℤ) + 1 by omega,
        show 2 * ((j : ℤ) + 2) = 2 * (j : ℤ) + 4 by omega] at hd
      linear_combination -4 * (-1 : ℝ) ^ (j - 1) * W ((j : ℤ) + 2) ^ 2 * hd
    _ = (-1 : ℝ) ^ (n + 1) * boundary W ((n : ℤ) + 2) + boundary W 2 := by
      rw [h]
      dsimp only [boundary]
      ring_nf
    _ = _ := by
      rw [scaled_boundary W s hW hpos hodd n, hbase]
      ring

private theorem brackets_nat (W : ℤ → ℝ) (n : ℕ) : brackets W n =
    fibR (↑(2 * n + 3) : ℤ) / (W (↑(n + 1) : ℤ) * W (↑(n + 2) : ℤ)) -
      fibR (↑(2 * n + 5) : ℤ) / (W (↑(n + 2) : ℤ) * W (↑(n + 3) : ℤ)) +
      fibR (↑(2 * n + 7) : ℤ) / (W (↑(n + 3) : ℤ) * W (↑(n + 4) : ℤ)) := by
  simp only [brackets, ratio, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    show 2 * ((n : ℤ) + 1) + 1 = 2 * (n : ℤ) + 3 by omega,
    show 2 * ((n : ℤ) + 2) + 1 = 2 * (n : ℤ) + 5 by omega,
    show 2 * ((n : ℤ) + 3) + 1 = 2 * (n : ℤ) + 7 by omega,
    show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by omega,
    show (n : ℤ) + 2 + 1 = (n : ℤ) + 3 by omega,
    show (n : ℤ) + 3 + 1 = (n : ℤ) + 4 by omega]

private theorem even_index (j : ℕ) : (2 * (j : ℤ) + 4) = (↑(2 * j + 4) : ℤ) := by
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

private theorem center_index (j : ℕ) : (j : ℤ) + 2 = (↑(j + 2) : ℤ) := by
  simp only [Nat.cast_add, Nat.cast_ofNat]

end GelinCesaroFinite

open GelinCesaroFinite generalized_fibonacci_gelin_cesaro_alternating_sum in
/-- **Alternating Fibonacci and Lucas sums from the Gelin–Cesàro identity.** Let $F_m$ and $L_m$
denote the Fibonacci and Lucas numbers. For every natural number $n$,
$$
\sum_{k=1}^{n} \frac{(-1)^{k-1} F_{k+2}^2 F_{2k+4}}{F_{k+2}^4 - 1}
= \frac{5}{6} + \frac{(-1)^{n+1}}{2} \left(\frac{F_{2n+3}}{F_{n+1} F_{n+2}} -
\frac{F_{2n+5}}{F_{n+2} F_{n+3}} + \frac{F_{2n+7}}{F_{n+3} F_{n+4}}\right)
$$
and
$$
\sum_{k=1}^{n} \frac{(-1)^{k-1} L_{k+2}^2 F_{2k+4}}{L_{k+2}^4 - 25}
= \frac{5}{14} + \frac{(-1)^{n+1}}{2} \left(\frac{F_{2n+3}}{L_{n+1} L_{n+2}} -
\frac{F_{2n+5}}{L_{n+2} L_{n+3}} + \frac{F_{2n+7}}{L_{n+3} L_{n+4}}\right).
$$

The source's limiting cases are not included: the absolute values of the summands tend to
$\sqrt{5}$ and $1/\sqrt{5}$, so the summands do not tend to $0$ and neither series converges.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 10
(`jis-2024-24.6.2-prop-10`). -/
public theorem alternating_sum_fib_sq_fib_div_fib_pow_four_sub (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (Nat.fib (k + 2) : ℝ) ^ 2 *
          (Nat.fib (2 * k + 4) : ℝ) / ((Nat.fib (k + 2) : ℝ) ^ 4 - 1) =
        5 / 6 + (-1 : ℝ) ^ (n + 1) / 2 *
          ((Nat.fib (2 * n + 3) : ℝ) / ((Nat.fib (n + 1) : ℝ) * (Nat.fib (n + 2) : ℝ)) -
            (Nat.fib (2 * n + 5) : ℝ) / ((Nat.fib (n + 2) : ℝ) * (Nat.fib (n + 3) : ℝ)) +
            (Nat.fib (2 * n + 7) : ℝ) / ((Nat.fib (n + 3) : ℝ) * (Nat.fib (n + 4) : ℝ))) ∧
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (lucasNumber (k + 2) : ℝ) ^ 2 *
          (Nat.fib (2 * k + 4) : ℝ) / ((lucasNumber (k + 2) : ℝ) ^ 4 - 25) =
        5 / 14 + (-1 : ℝ) ^ (n + 1) / 2 *
          ((Nat.fib (2 * n + 3) : ℝ) /
              ((lucasNumber (n + 1) : ℝ) * (lucasNumber (n + 2) : ℝ)) -
            (Nat.fib (2 * n + 5) : ℝ) /
              ((lucasNumber (n + 2) : ℝ) * (lucasNumber (n + 3) : ℝ)) +
            (Nat.fib (2 * n + 7) : ℝ) /
              ((lucasNumber (n + 3) : ℝ) * (lucasNumber (n + 4) : ℝ))) := by
  constructor
  · have h := specialization fibR 1 1 (5 / 6) one_ne_zero fibR_rec fibR_ne_zero
      (by simpa only [one_mul] using fibR_odd)
      (fun i => by rw [one_mul, fibR_double, lucasR, add_comm (fibR (i + 1))])
      (by norm_num [fibR])
      (by norm_num [boundary, fibR, Int.fib, Nat.fib, Function.iterate_succ_apply']) n
    simpa only [even_index, center_index, brackets_nat, fibR_nat] using h
  · have h := specialization lucasR 5 25 (5 / 14) (by norm_num) lucasR_rec lucasR_ne_zero lucasR_odd
      (fun i => by rw [lucasR_neighbors, fibR_double]; ring)
      (by norm_num [lucasR, fibR, Int.fib, Nat.fib, Function.iterate_succ_apply'])
      (by norm_num [boundary, lucasR, fibR, Int.fib, Nat.fib, Function.iterate_succ_apply']) n
    simpa only [even_index, center_index, brackets_nat, fibR_nat, lucasR_nat] using h

end MetaMathlibExt
