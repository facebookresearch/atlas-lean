/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralPellBisectors
import Mathlib.Tactic.LinearCombination

/-!
# Basic properties of the negative Pell sequences

Suppose `d > 1` and `x² - d y² = -1` has an integral solution. The two coordinates of the
powers of the fundamental negative Pell solution have alternating norm. The second coordinate
is strictly increasing from index zero; the first is strictly increasing from index one.
Evaluating the same recurrence at both real square roots of `d` gives closed forms for both
coordinates. The proof does not require the square-free hypothesis of the source.
For natural indices $m > n$, the sum and difference formulas use only solvability of
$x^2 - d y^2 = -1$ over the integers; they also hold at $d = 1$.

## References

- Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
  Rational Slopes*, INTEGERS 24 (2024), Article A111, pp. 1–26, Proposition 5,
  equations (23)–(26), p. 18, and Proposition 7, equations (33)–(36), pp. 21–22.
  https://math.colgate.edu/~integers/y111/y111.pdf
- Thomas Koshy, *Pell and Pell–Lucas Numbers with Applications*, Springer, 2014, §2.4,
  cited by Hirotsu for Proposition 5.
- The proof of growth via the recurrence follows `negPellG_strictMono` in
  `MathlibExt.NumberTheory.NegativePellDivisibility`. Here the positivity of the fundamental
  coordinates, also used in that module's `negPellFund_pos_spec`, follows from the public
  norm identity at index one.
-/

namespace MetaMathlibExt

/-- **Basic properties of the negative Pell sequences.** Let $d > 1$ be a natural number such that
$x^2 - d y^2 = -1$ has an integral solution, let $(X, Y)$ be its solution in natural numbers with
least positive $Y$, and define integers $f_n, g_n$ by $(X + Y\sqrt{d})^n = f_n + g_n\sqrt{d}$.
Then $f_n^2 - d g_n^2 = (-1)^n$ for every $n \ge 0$, the sequence $(g_n)_{n \ge 0}$ is strictly
increasing, the sequence $(f_n)_{n \ge 1}$ is strictly increasing, and, with the real numbers
$\varepsilon = X + Y\sqrt{d}$ and $\varepsilon' = X - Y\sqrt{d}$, for every $n \ge 0$
$$f_n = \frac{\varepsilon^n + \varepsilon'^n}{2},$$
$$g_n = \frac{\varepsilon^n - \varepsilon'^n}{2\sqrt{d}}.$$

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Proposition 5 (`integers-2024-A111-prop-5`). -/
public theorem negPell_sequences_basic (d : ℕ) (hd : 1 < d)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) :
    (∀ n : ℕ, negPellF d n ^ 2 - d * negPellG d n ^ 2 = (-1) ^ n) ∧
      StrictMono (negPellG d) ∧ StrictMonoOn (negPellF d) (Set.Ici 1) ∧
      ∀ n : ℕ,
        (negPellF d n : ℝ) = ((negPellFundX d + negPellFundY d * √d) ^ n +
          (negPellFundX d - negPellFundY d * √d) ^ n) / 2 ∧
        (negPellG d n : ℝ) = ((negPellFundX d + negPellFundY d * √d) ^ n -
          (negPellFundX d - negPellFundY d * √d) ^ n) / (2 * √d) := by
  have hnorm := negPell_norm_of_solvable d hneg
  have hFund : (negPellFundX d : ℤ) ^ 2 - d * (negPellFundY d : ℤ) ^ 2 = -1 := by
    have hX : negPellF d 1 = negPellFundX d := by simpa using (negPell_succ d 0).1
    have hY : negPellG d 1 = negPellFundY d := by simpa using (negPell_succ d 0).2
    simpa only [hX, hY, pow_one] using hnorm 1
  have hd' : (1 : ℤ) < d := by exact_mod_cast hd
  have hY : (0 : ℤ) < negPellFundY d := by
    by_contra! h
    have hy : (negPellFundY d : ℤ) = 0 := le_antisymm h (by positivity)
    simp [hy] at hFund
    have hx := sq_nonneg (negPellFundX d : ℤ)
    omega
  have hX : (1 : ℤ) ≤ negPellFundX d := by
    have hY1 : (1 : ℤ) ≤ negPellFundY d := by omega
    have hYsq : (1 : ℤ) ≤ (negPellFundY d : ℤ) ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 1) hY1 2
    have hmul : (d : ℤ) ≤ d * (negPellFundY d : ℤ) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hYsq (show (0 : ℤ) ≤ d by positivity)
    by_contra! h
    have hx : (negPellFundX d : ℤ) = 0 := by
      have : (0 : ℤ) ≤ negPellFundX d := by positivity
      omega
    simp [hx] at hFund
    omega
  have hpos (n : ℕ) : 0 < negPellF d n ∧ 0 ≤ negPellG d n := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hnF, hnG⟩ := ih
      have hx : (0 : ℤ) < negPellFundX d := by omega
      rw [(negPell_succ d n).1, (negPell_succ d n).2]
      constructor <;> positivity
  have hGmono : StrictMono (negPellG d) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [(negPell_succ d n).2]
    calc
      negPellG d n = negPellG d n * 1 := (mul_one _).symm
      _ ≤ negPellG d n * negPellFundX d := mul_le_mul_of_nonneg_left hX (hpos n).2
      _ < _ := lt_add_of_pos_left _ (mul_pos (hpos n).1 hY)
  have hFstep (n : ℕ) (hn : 0 < n) : negPellF d n < negPellF d (n + 1) := by
    have hnG : 0 < negPellG d n := by simpa using hGmono hn
    have hdpos : (0 : ℤ) < d := by omega
    rw [(negPell_succ d n).1]
    calc
      negPellF d n = negPellF d n * 1 := (mul_one _).symm
      _ ≤ negPellF d n * negPellFundX d := mul_le_mul_of_nonneg_left hX (hpos n).1.le
      _ < _ := lt_add_of_pos_right _ (mul_pos (mul_pos hdpos hnG) hY)
  have hFmono : StrictMonoOn (negPellF d) (Set.Ici 1) := by
    have hshift : StrictMono (fun n : ℕ => negPellF d (n + 1)) :=
      strictMono_nat_of_lt_succ fun n => hFstep (n + 1) (Nat.succ_pos n)
    intro m hm n hn hmn
    have hm' : 1 ≤ m := hm
    have hn' : 1 ≤ n := hn
    simpa only [Nat.sub_add_cancel hm', Nat.sub_add_cancel hn'] using
      hshift (show m - 1 < n - 1 by omega)
  -- The same induction works at either real square root of `d`.
  have hpower (r : ℝ) (hr : r ^ 2 = d) (n : ℕ) :
      (negPellF d n : ℝ) + (negPellG d n : ℝ) * r =
        (negPellFundX d + negPellFundY d * r) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hF, hG⟩ := negPell_succ d n
      rw [pow_succ, ← ih, hF, hG]
      push_cast
      linear_combination -(negPellG d n : ℝ) * (negPellFundY d : ℝ) * hr
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ d by positivity)
  have hspos : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  refine ⟨hnorm, hGmono, hFmono, fun n => ?_⟩
  have hp := hpower (√(d : ℝ)) hs n
  have hm : (negPellF d n : ℝ) - (negPellG d n : ℝ) * √d =
      (negPellFundX d - negPellFundY d * √d) ^ n := by
    simpa only [mul_neg, ← sub_eq_add_neg] using
      hpower (-√(d : ℝ)) (by simpa only [neg_sq] using hs) n
  constructor
  · apply (eq_div_iff two_ne_zero).2
    linear_combination hp + hm
  · apply (eq_div_iff (mul_ne_zero two_ne_zero hspos.ne')).2
    linear_combination hp - hm

/-- **Sum and difference formulas for the negative Pell sequences.** Let $d$ be a natural number
such that $x^2 - d y^2 = -1$ has an integral solution, let $(X, Y)$ be its solution in natural
numbers with least positive $Y$, and define integers $f_n, g_n$ by
$(X + Y\sqrt{d})^n = f_n + g_n\sqrt{d}$, computed formally with $(\sqrt{d})^2 = d$. Let $m > n$
be natural numbers. If $n$ is even, then
$$f_{m+n} + f_{m-n} = 2 f_m f_n, \qquad f_{m+n} - f_{m-n} = 2 d g_m g_n,$$
$$g_{m+n} + g_{m-n} = 2 g_m f_n, \qquad g_{m+n} - g_{m-n} = 2 f_m g_n;$$
if $n$ is odd, then
$$f_{m+n} + f_{m-n} = 2 d g_m g_n, \qquad f_{m+n} - f_{m-n} = 2 f_m f_n,$$
$$g_{m+n} + g_{m-n} = 2 f_m g_n, \qquad g_{m+n} - g_{m-n} = 2 g_m f_n.$$

The source also assumes $d > 1$, which is not needed.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Proposition 7 (`integers-2024-A111-prop-7`). -/
public theorem negPell_sum_difference_formulas (d : ℕ)
    (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) (m n : ℕ) (hnm : n < m) :
    negPellF d (m + n) + negPellF d (m - n) =
        (if n % 2 = 0 then 2 * negPellF d m * negPellF d n
          else 2 * d * negPellG d m * negPellG d n) ∧
      negPellF d (m + n) - negPellF d (m - n) =
        (if n % 2 = 0 then 2 * d * negPellG d m * negPellG d n
          else 2 * negPellF d m * negPellF d n) ∧
      negPellG d (m + n) + negPellG d (m - n) =
        (if n % 2 = 0 then 2 * negPellG d m * negPellF d n
          else 2 * negPellF d m * negPellG d n) ∧
      negPellG d (m + n) - negPellG d (m - n) =
        (if n % 2 = 0 then 2 * negPellF d m * negPellG d n
          else 2 * negPellG d m * negPellF d n) := by
  obtain ⟨hFadd, hGadd⟩ := negPell_add d m n
  obtain ⟨hFm, hGm⟩ := negPell_add d (m - n) n
  rw [Nat.sub_add_cancel hnm.le] at hFm hGm
  have hnorm := negPell_norm_of_solvable d hneg n
  -- Multiplying the coordinates at m by the conjugate of the power at n
  -- leaves the coordinates at m - n times the signed norm at n.
  have hFdiff : negPellF d m * negPellF d n - d * negPellG d m * negPellG d n =
      (-1 : ℤ) ^ n * negPellF d (m - n) := by
    rw [hFm, hGm]
    linear_combination negPellF d (m - n) * hnorm
  have hGdiff : negPellG d m * negPellF d n - negPellF d m * negPellG d n =
      (-1 : ℤ) ^ n * negPellG d (m - n) := by
    rw [hFm, hGm]
    linear_combination negPellG d (m - n) * hnorm
  simp only [neg_one_pow_eq_ite, Nat.even_iff] at hFdiff hGdiff
  rw [hFadd, hGadd]
  by_cases heven : n % 2 = 0
  · simp only [ite_eq_left heven, one_mul] at hFdiff hGdiff ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -hFdiff
    · linear_combination hFdiff
    · linear_combination -hGdiff
    · linear_combination hGdiff
  · simp only [ite_eq_right heven, neg_one_mul] at hFdiff hGdiff ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination hFdiff
    · linear_combination -hFdiff
    · linear_combination hGdiff
    · linear_combination -hGdiff

end MetaMathlibExt
