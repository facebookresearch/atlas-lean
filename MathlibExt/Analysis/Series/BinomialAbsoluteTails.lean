/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Absolute tails of real binomial series -/

public section

open Filter Finset Set
open scoped Topology

namespace Real

private lemma choose_step (a : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose a (k + 1) = (a - k) * Ring.choose a k := by
  simpa [nsmul_eq_mul, mul_comm] using Ring.choose_smul_choose a (Nat.le_succ k)

private lemma weighted_step {a : ℝ} {k : ℕ} (hak : a ≤ k) :
    ((k : ℝ) + 1) * |Ring.choose a (k + 1)| = ((k : ℝ) - a) * |Ring.choose a k| := by
  simpa only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1),
    abs_sub_comm a (k : ℝ), abs_of_nonneg (sub_nonneg.mpr hak)] using congrArg abs (choose_step a k)

-- A summable nonnegative tail cannot have all its index-weighted terms bounded below
-- by a positive number: divide by that number and compare with the harmonic series.
private lemma no_harmonic_floor {b : ℕ → ℝ} (hb : Summable b) {N : ℕ} (hN : 0 < N)
    {c : ℝ} (hc : 0 < c) (h : ∀ k, c ≤ ((k + N : ℕ) : ℝ) * b k) : False := by
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff N).mp
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (hb.div_const c)
  intro k
  have hk : 0 < ((k + N : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_right k hN
  rw [inv_eq_one_div, div_le_div_iff₀ hk hc, one_mul, mul_comm]
  exact h k

/-- **Exact absolute tail of a real binomial series.** Let $a>0$ be real and $N$ a natural
number with $a\le N$. The sum of $|\binom{a}{k}|$ over $k\ge N$ is
$N|\binom{a}{N}|/a$. The formula includes terminating series.

Source: proved here. Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/), v6.3,
§11.3, Exercise 11.3.9(a), p. 162, asks for the binomial series radius and convergence inside
the unit disk, not for the absolute tail on its boundary. -/
theorem hasSum_abs_choose_tail {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : a ≤ N) :
    HasSum (fun k : ℕ => |Ring.choose a (k + N)|) (N * |Ring.choose a N| / a) := by
  let b (k : ℕ) := |Ring.choose a (k + N)|
  let R (k : ℕ) := ((k + N : ℕ) : ℝ) * b k
  have hn (k : ℕ) : 0 ≤ b k := abs_nonneg _
  have hR (k : ℕ) : 0 ≤ R k := mul_nonneg (by positivity) (hn k)
  have step (k : ℕ) : R (k + 1) = R k - a * b k := by
    have h := weighted_step (a := a) (k := k + N) (by push_cast; linarith)
    simpa only [R, b, Nat.succ_add, Nat.cast_succ, sub_mul] using h
  have hsum (n : ℕ) : (∑ k ∈ range n, b k) = (R 0 - R n) / a := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, step]; field_simp; ring
  have hs : Summable b := summable_of_sum_range_le hn fun n => (hsum n).le.trans
    (div_le_div_of_nonneg_right (sub_le_self _ (hR n)) ha.le)
  have anti : Antitone R := by
    apply antitone_nat_of_succ_le
    intro k
    rw [step]
    exact sub_le_self _ (mul_nonneg ha.le (hn k))
  have hb : BddBelow (range R) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hR k⟩
  have hzero : (⨅ k, R k) = 0 := by
    apply le_antisymm _ (le_ciInf hR)
    by_contra! hp
    have hpN : 0 < N := by exact_mod_cast ha.trans_le hN
    exact no_harmonic_floor hs hpN hp (ciInf_le hb)
  have hlim := tendsto_atTop_ciInf anti hb
  rw [hzero] at hlim
  apply (hasSum_iff_tendsto_nat_of_nonneg hn _).mpr
  simp_rw [hsum]
  simpa [R, b] using ((tendsto_const_nhds (x := R 0)).sub hlim).div_const a

/-- **Absolute convergence on the unit circle for real binomial exponents.** Let $a$ be real
and let $z\in\mathbb C$ satisfy $|z|=1$. The series of absolute values of
$\binom{a}{n}z^n$ converges exactly when $a\ge0$.

Source: proved here. Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/), v6.3, §11.3,
Exercise 11.3.9(a), p. 162, asks about the radius and interior of the disk for complex exponents.
The boundary classification here concerns real exponents and absolute convergence only. -/
theorem summable_norm_choose_mul_pow_iff {z : ℂ} (hz : ‖z‖ = 1) (a : ℝ) :
    Summable (fun n : ℕ => ‖((Ring.choose a n : ℝ) : ℂ) * z ^ n‖) ↔ 0 ≤ a := by
  simp only [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · intro hs
    by_contra! ha
    have h (n : ℕ) : |a| ≤ (((n + 1 : ℕ) : ℝ)) * |Ring.choose a (n + 1)| := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, weighted_step (by push_cast; linarith : a ≤ ((n + 1 : ℕ) : ℝ))]
        exact ih.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    exact no_harmonic_floor ((summable_nat_add_iff 1).mpr hs) Nat.zero_lt_one
      (abs_pos.mpr ha.ne) h
  · intro ha
    rcases ha.lt_or_eq with ha | rfl
    · obtain ⟨N, hN⟩ := exists_nat_ge a
      exact (summable_nat_add_iff N).mp (hasSum_abs_choose_tail ha hN).summable
    · apply (summable_nat_add_iff 1).mp
      simp [Ring.choose_zero_succ]

end Real
