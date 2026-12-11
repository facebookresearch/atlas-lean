/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.TwoFanIntersections
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intersection points of two equal fans

We specialize the two-fan intersection count to equal fan sizes.
-/

namespace MetaMathlibExt

open scoped BigOperators

private theorem twice_sum_Icc (k : ℕ) :
    2 * (∑ s ∈ Finset.Icc 1 k, (s : ℤ)) = (k : ℤ) * ((k : ℤ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega) (fun s => (s : ℤ)), mul_add, ih, Nat.cast_succ]
    ring

/-- **Blomberg's conjecture on intersection points of two equal fans.** Let $n \ge 1$,
$P = (-1, 0)$ and $Q = (1, 0)$. From $P$ draw the $n$ closed rays at angles $\pi - 2\pi s/n$ for
$0 \le s < n$, and from $Q$ the $n$ closed rays at angles $2\pi t/n$ for $0 \le t < n$. Then the
number of points that are $P$, $Q$, or a point off the $x$-axis lying on a ray from $P$ and on a
ray from $Q$ is $(n^2 + 7)/4$ for odd $n$ and $(n^2 - 6n + 16)/4$ for even $n$ (A338042).

Off the $x$-axis these are exactly the points where two rays meet; on the axis, rays meet only at
$P$, $Q$ or along overlapping segments, which are not counted.

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Corollary 17 (`jis-2026-26.1.8-cor-17`). -/
public theorem two_fan_ray_intersection_count_diag (n : ℕ) (hn : 1 ≤ n) :
    let rayP : ℕ → Set (ℝ × ℝ) := fun s => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (-1 + r * Real.cos (Real.pi - 2 * Real.pi * s / n),
        r * Real.sin (Real.pi - 2 * Real.pi * s / n))}
    let rayQ : ℕ → Set (ℝ × ℝ) := fun t => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (1 + r * Real.cos (2 * Real.pi * t / n), r * Real.sin (2 * Real.pi * t / n))}
    let pts : Set (ℝ × ℝ) := {(-1, 0), (1, 0)} ∪
      {X | X.2 ≠ 0 ∧ ∃ s < n, ∃ t < n, X ∈ rayP s ∧ X ∈ rayQ t}
    (pts.ncard : ℚ) = if Odd n then ((n : ℚ) ^ 2 + 7) / 4 else ((n : ℚ) ^ 2 - 6 * n + 16) / 4 := by
  let k := (n - 1) / 2
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hquot (s : ℕ) : (n * s : ℚ) / n = s := by
    rw [mul_comm, mul_div_cancel_right₀ _ hnq]
  have hceil (s : ℕ) : ⌈(s : ℚ) - 1 / 2⌉ = (s : ℤ) := by
    apply Int.ceil_eq_iff.mpr
    push_cast
    constructor <;> linarith
  have hcount := two_fan_ray_intersection_count n n hn hn
  dsimp only at hcount ⊢
  simp only [hquot, hceil, Int.ceil_natCast] at hcount
  rw [twice_sum_Icc k] at hcount
  by_cases ho : Odd n
  · rw [ite_eq_left ho] at hcount ⊢
    have hcountQ := congrArg (Int.cast : ℤ → ℚ) hcount
    push_cast at hcountQ
    obtain ⟨j, hj⟩ := ho
    have hnk : (n : ℚ) = 2 * (k : ℚ) + 1 := by
      exact_mod_cast (show n = 2 * k + 1 by dsimp [k]; omega)
    rw [hcountQ, hnk]
    ring
  · rw [ite_eq_right ho] at hcount ⊢
    change _ = (k : ℤ) * ((k : ℤ) + 1) - 2 * (k : ℤ) + 2 at hcount
    have hcountQ := congrArg (Int.cast : ℤ → ℚ) hcount
    push_cast at hcountQ
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp ho
    have hnk : (n : ℚ) = 2 * (k : ℚ) + 2 := by
      exact_mod_cast (show n = 2 * k + 2 by dsimp [k]; omega)
    rw [hcountQ, hnk]
    ring

end MetaMathlibExt
