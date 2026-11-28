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
# Addition and doubling formulas for the negative Pell sequences

Let `d` be a natural number such that `x² - d y² = -1` has an integral solution. For natural
indices `n ≤ m`, the recurrence gives the two addition and two subtraction formulas for the
coordinates at `m + n` and `m - n`, and setting the summands equal gives the two doubling formulas.
Advancing both indices in the subtraction formulas multiplies the bilinear expressions before sign
correction by the fundamental solution's norm, `-1`. Unlike the source, the argument needs neither
`d > 1` nor square-freeness.

## References

- Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
  Rational Slopes*, INTEGERS 24 (2024), Article A111, pp. 1–26, Proposition 6(a)–(b),
  equations (27)–(32), p. 19.
- Thomas Koshy, *Pell and Pell–Lucas Numbers with Applications*, Springer, 2014, §2.4,
  cited by Hirotsu for the negative Pell sequences in Proposition 5.
- Paulo Ribenboim, *The New Book of Prime Number Records*, Springer, 1996, Chapter 2, IV,
  cited by Hirotsu for the corresponding Lucas sequence identities.
- The conversion from integral to natural solutions follows the proof of `negPellG_le_negPellF`
  in `MathlibExt.NumberTheory.GeneralPellBisectors`.
-/

namespace MetaMathlibExt

/-- **Addition and doubling formulas for the negative Pell sequences.** Let $d$ be a natural
number such that $x^2 - dy^2 = -1$ has an integral solution, let $(X, Y)$ be the solution of
$x^2 - dy^2 = -1$ in natural numbers with the least positive $Y$, and let $f_n$ and $g_n$ be the
integers defined by $f_0 = 1$, $g_0 = 0$, $f_{n+1} = X f_n + dY g_n$ and
$g_{n+1} = Y f_n + X g_n$, so that $(X + Y\sqrt d)^n = f_n + g_n \sqrt d$. Then for all natural
numbers $n \le m$,
$$
\begin{aligned}
f_{m+n} &= f_m f_n + d g_m g_n, & g_{m+n} &= f_m g_n + g_m f_n, \\
f_{m-n} &= (-1)^n (f_m f_n - d g_m g_n), & g_{m-n} &= (-1)^{n+1} (f_m g_n - g_m f_n), \\
f_{2n} &= f_n^2 + d g_n^2, & g_{2n} &= 2 f_n g_n.
\end{aligned}
$$

The paper also assumes $d > 1$; this is not needed.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Proposition 6 (`integers-2024-A111-prop-6`). -/
public theorem negPell_addition_formulas (d : ℕ) (hneg : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1)
    (m n : ℕ) (hnm : n ≤ m) :
    negPellF d (m + n) = negPellF d m * negPellF d n + d * negPellG d m * negPellG d n ∧
      negPellG d (m + n) = negPellF d m * negPellG d n + negPellG d m * negPellF d n ∧
      negPellF d (m - n) =
        (-1) ^ n * (negPellF d m * negPellF d n - d * negPellG d m * negPellG d n) ∧
      negPellG d (m - n) =
        (-1) ^ (n + 1) * (negPellF d m * negPellG d n - negPellG d m * negPellF d n) ∧
      negPellF d (2 * n) = negPellF d n ^ 2 + d * negPellG d n ^ 2 ∧
      negPellG d (2 * n) = 2 * negPellF d n * negPellG d n := by
  have hadd (a b : ℕ) :
      negPellF d (a + b) = negPellF d a * negPellF d b + d * negPellG d a * negPellG d b ∧
      negPellG d (a + b) = negPellF d a * negPellG d b + negPellG d a * negPellF d b := by
    induction b with
    | zero => simp
    | succ b ih =>
      obtain ⟨hFa, hGa⟩ := negPell_succ d (a + b)
      obtain ⟨hFb, hGb⟩ := negPell_succ d b
      rw [Nat.add_succ, hFa, hGa, hFb, hGb, ih.1, ih.2]
      constructor <;> ring
  have hnorm : (negPellFundX d : ℤ) ^ 2 - d * (negPellFundY d : ℤ) ^ 2 = -1 := by
    obtain ⟨x, y, hxy⟩ := hneg
    have hy : y ≠ 0 := by
      rintro rfl
      simp at hxy
      have := sq_nonneg x
      omega
    have habs : (x.natAbs : ℤ) ^ 2 + 1 = (d : ℤ) * (y.natAbs : ℤ) ^ 2 := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]
      omega
    have h := (negPellFund_spec (d := d)
      ⟨y.natAbs, Int.natAbs_pos.mpr hy, x.natAbs, by exact_mod_cast habs⟩).2
    have hcast : (negPellFundX d : ℤ) ^ 2 + 1 = (d : ℤ) * (negPellFundY d : ℤ) ^ 2 := by
      exact_mod_cast h
    omega
  -- Advance both indices together; the norm cancels the additional sign in each coordinate.
  have hsub (a b : ℕ) :
      negPellF d a = (-1) ^ b *
        (negPellF d (a + b) * negPellF d b - d * negPellG d (a + b) * negPellG d b) ∧
      negPellG d a = (-1) ^ (b + 1) *
        (negPellF d (a + b) * negPellG d b - negPellG d (a + b) * negPellF d b) := by
    induction b with
    | zero => simp
    | succ b ih =>
      obtain ⟨hFa, hGa⟩ := negPell_succ d (a + b)
      obtain ⟨hFb, hGb⟩ := negPell_succ d b
      rw [Nat.add_succ a b, hFa, hGa, hFb, hGb]
      constructor
      · rw [ih.1, pow_succ (-1 : ℤ) b]
        linear_combination ((-1 : ℤ) ^ b *
          (negPellF d (a + b) * negPellF d b - d * negPellG d (a + b) * negPellG d b)) * hnorm
      · rw [ih.2, pow_succ (-1 : ℤ) (b + 1)]
        linear_combination ((-1 : ℤ) ^ (b + 1) *
          (negPellF d (a + b) * negPellG d b - negPellG d (a + b) * negPellF d b)) * hnorm
  obtain ⟨hsubF, hsubG⟩ := hsub (m - n) n
  rw [Nat.sub_add_cancel hnm] at hsubF hsubG
  obtain ⟨haddF, haddG⟩ := hadd m n
  obtain ⟨hdoubleF, hdoubleG⟩ := hadd n n
  rw [two_mul]
  refine ⟨haddF, haddG, hsubF, hsubG, ?_, ?_⟩
  · rw [hdoubleF]
    ring
  · rw [hdoubleG]
    ring

end MetaMathlibExt
