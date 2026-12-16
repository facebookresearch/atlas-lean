/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Ratio criteria for real sequences

These criteria concern the terms of a sequence, not convergence of their series.
The ratios are formed in the reals before passage to extended-real limits.
-/

public section

open Filter Set Topology

namespace Real

/-- **Decay from an eventual upper bound on successive ratios.** Let $(x_n)_{n\ge0}$
be a real sequence with no zero term. If a real number $r<1$ satisfies
$|x_{n+1}|/|x_n|\le r$ for all sufficiently large $n$, then $x_n\to0$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.13(a), p. 71, https://www.jirka.org/ra/. Indices are shifted to start at
zero. -/
theorem tendsto_zero_of_eventually_abs_ratio_le {x : ℕ → ℝ} (hx : ∀ n, x n ≠ 0)
    {r : ℝ} (hr : r < 1) (h : ∀ᶠ n in atTop, |x (n + 1)| / |x n| ≤ r) :
    Tendsto x atTop (𝓝 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le hr
  filter_upwards [h] with n hn
  simpa only [Real.norm_eq_abs] using (div_le_iff₀ (abs_pos.mpr (hx n))).mp hn

/-- **Unboundedness from an eventual lower bound on successive ratios.** Let
$(x_n)_{n\ge0}$ be a real sequence with no zero term. If a real number $r>1$ satisfies
$|x_{n+1}|/|x_n|\ge r$ for all sufficiently large $n$, the set of absolute values
$\{|x_n|:n\ge0\}$ has no upper bound.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.13(b), p. 71, https://www.jirka.org/ra/. Indices are shifted to start at
zero. -/
theorem not_bddAbove_abs_of_eventually_le_ratio {x : ℕ → ℝ} (hx : ∀ n, x n ≠ 0)
    {r : ℝ} (hr : 1 < r) (h : ∀ᶠ n in atTop, r ≤ |x (n + 1)| / |x n|) :
    ¬ BddAbove (range fun n ↦ |x n|) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hg : Tendsto (fun k ↦ |x (N + k)|) atTop atTop := by
    apply tendsto_atTop_of_geom_le (by simpa using abs_pos.mpr (hx N)) hr
    intro k
    exact (le_div_iff₀ (abs_pos.mpr (hx (N + k)))).mp (hN _ (Nat.le_add_right N k))
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := (hg.eventually (eventually_gt_atTop C)).exists
  exact hk.not_ge (hC (mem_range_self (N + k)))

/-- **Ratio test for a real sequence.** Suppose $(x_n)_{n\ge0}$ is real, each term is
nonzero, and the ratios $|x_{n+1}|/|x_n|$ converge to a real number $L$. If $L<1$, the
sequence tends to zero. If $L>1$, its absolute values are unbounded and the sequence has
no real limit.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.2, Lemma 2.2.12, pp. 68–69,
https://www.jirka.org/ra/. -/
theorem sequence_ratio_test {x : ℕ → ℝ} (hx : ∀ n, x n ≠ 0) {L : ℝ}
    (h : Tendsto (fun n ↦ |x (n + 1)| / |x n|) atTop (𝓝 L)) :
    (L < 1 → Tendsto x atTop (𝓝 0)) ∧
      (1 < L → ¬ BddAbove (range fun n ↦ |x n|) ∧ ¬ ∃ a, Tendsto x atTop (𝓝 a)) := by
  constructor
  · intro hL
    obtain ⟨r, hLr, hr⟩ := exists_between hL
    exact tendsto_zero_of_eventually_abs_ratio_le hx hr (h.eventually_le_const hLr)
  · intro hL
    obtain ⟨r, hr, hrL⟩ := exists_between hL
    have hu := not_bddAbove_abs_of_eventually_le_ratio hx hr (h.eventually_const_le hrL)
    exact ⟨hu, fun ⟨_, ha⟩ ↦ hu ha.abs.bddAbove_range⟩

/-- **Decay when the upper limit of successive ratios is below one.** Let $(x_n)_{n\ge0}$
be a real sequence without zero terms. If the limit superior of $|x_{n+1}|/|x_n|$ in the
extended real line is strictly less than $1$, then $x_n\to0$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercise 2.3.15(a), p. 82, https://www.jirka.org/ra/. Definition 2.3.12, p. 80, gives the
extended-real upper limit for unbounded sequences. Here the indices start at zero. -/
theorem tendsto_zero_of_limsup_abs_ratio_lt_one {x : ℕ → ℝ} (hx : ∀ n, x n ≠ 0)
    (h : limsup (fun n ↦ ((|x (n + 1)| / |x n| : ℝ) : EReal)) atTop < 1) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨r, hL, hr⟩ := EReal.exists_between_coe_real h
  apply tendsto_zero_of_eventually_abs_ratio_le hx (EReal.coe_lt_coe_iff.mp hr)
  filter_upwards [eventually_lt_of_limsup_lt hL] with n hn
  exact (EReal.coe_lt_coe_iff.mp hn).le

/-- **Unboundedness when the lower limit of successive ratios exceeds one.** Let
$(x_n)_{n\ge0}$ be a real sequence without zero terms. If the limit inferior of
$|x_{n+1}|/|x_n|$ in the extended real line exceeds $1$, then the set
$\{|x_n|:n\ge0\}$ has no upper bound.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercise 2.3.15(b), p. 82, https://www.jirka.org/ra/. Definition 2.3.12, p. 80, gives the
extended-real lower limit for unbounded sequences. Here the indices start at zero. -/
theorem not_bddAbove_abs_of_one_lt_liminf_ratio {x : ℕ → ℝ} (hx : ∀ n, x n ≠ 0)
    (h : 1 < liminf (fun n ↦ ((|x (n + 1)| / |x n| : ℝ) : EReal)) atTop) :
    ¬ BddAbove (range fun n ↦ |x n|) := by
  obtain ⟨r, hr, hL⟩ := EReal.exists_between_coe_real h
  apply not_bddAbove_abs_of_eventually_le_ratio hx (EReal.coe_lt_coe_iff.mp hr)
  filter_upwards [eventually_lt_of_lt_liminf hL] with n hn
  exact (EReal.coe_lt_coe_iff.mp hn).le

end Real
