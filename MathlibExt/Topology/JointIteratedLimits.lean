/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Joint and iterated limits of double sequences

A joint limit of a double sequence forces every existing iterated limit to equal it, since the
estimate defining the joint limit survives passing to the limit in one index. The sequence
$(-1)^{n+m}/\min\{n,m\}$ for $n,m\ge1$ has joint limit zero although no row and no column
converges.
-/

public section

open Filter Topology

namespace Real

/-- **Iterated limits agree with the joint limit.** Let $(x_{n,m})$ be a double sequence of real
numbers with joint limit $L$: for every $\varepsilon>0$ there is $M$ such that
$|x_{n,m}-L|<\varepsilon$ whenever $n\ge M$ and $m\ge M$. If $\lim_{m\to\infty}x_{n,m}=a_n$ for
every $n$ and $\lim_{n\to\infty}x_{n,m}=b_m$ for every $m$, then $a_n\to L$ and $b_m\to L$; that
is, both iterated limits exist and equal $L$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.13, p. 244, https://www.jirka.org/ra/. -/
theorem tendsto_iterated_of_tendsto_prod {x : ℕ → ℕ → ℝ} {L : ℝ} {a b : ℕ → ℝ}
    (hx : Tendsto (fun p : ℕ × ℕ ↦ x p.1 p.2) (atTop ×ˢ atTop) (𝓝 L))
    (ha : ∀ n, Tendsto (fun m ↦ x n m) atTop (𝓝 (a n)))
    (hb : ∀ m, Tendsto (fun n ↦ x n m) atTop (𝓝 (b m))) :
    Tendsto a atTop (𝓝 L) ∧ Tendsto b atTop (𝓝 L) := by
  have key : ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ m ≥ M, dist (x n m) L < ε := by
    intro ε hε
    have h := Metric.tendsto_nhds.mp hx ε hε
    rw [prod_atTop_atTop_eq, eventually_atTop_prod_self'] at h
    obtain ⟨M, hM⟩ := h
    exact ⟨M, fun n hn m hm ↦ hM n hn m hm⟩
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := key (ε / 2) (half_pos hε)
    refine ⟨M, fun n hn ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    refine le_of_tendsto ((ha n).dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop M] with m hm
    exact (hM n hn m hm).le
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := key (ε / 2) (half_pos hε)
    refine ⟨M, fun m hm ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    refine le_of_tendsto ((hb m).dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop M] with n hn
    exact (hM n hn m hm).le

/-- The double sequence `(-1) ^ (n + m) / min (n + 1) (m + 1)`. -/
private noncomputable def osc (n m : ℕ) : ℝ := (-1) ^ (n + m) / (min (n + 1) (m + 1) : ℕ)

private theorem osc_comm (n m : ℕ) : osc n m = osc m n := by
  unfold osc; rw [add_comm n m, min_comm]

private theorem not_tendsto_osc_row (n : ℕ) (L : ℝ) :
    ¬ Tendsto (fun m ↦ osc n m) atTop (𝓝 L) := by
  intro h
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have heven : ∀ k : ℕ, osc n (n + 2 * k) = 1 / ((n : ℝ) + 1) := by
    intro k
    unfold osc
    rw [min_eq_left (by omega), show n + (n + 2 * k) = 2 * (n + k) by ring, pow_mul]
    norm_num
  have hodd : ∀ k : ℕ, osc n (n + 2 * k + 1) = -(1 / ((n : ℝ) + 1)) := by
    intro k
    unfold osc
    rw [min_eq_left (by omega), show n + (n + 2 * k + 1) = 2 * (n + k) + 1 by ring, pow_succ,
      pow_mul]
    norm_num
    ring
  have hseq1 : Tendsto (fun k : ℕ ↦ n + 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by simp only [id_eq]; omega) tendsto_id
  have hseq2 : Tendsto (fun k : ℕ ↦ n + 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by simp only [id_eq]; omega) tendsto_id
  have h1 := h.comp hseq1
  have h2 := h.comp hseq2
  simp only [Function.comp_def, heven, hodd] at h1 h2
  have e1 := tendsto_nhds_unique tendsto_const_nhds h1
  have e2 := tendsto_nhds_unique tendsto_const_nhds h2
  linarith

/-- **A double sequence without iterated limits.** Let $x_{n,m}=(-1)^{n+m}/\min\{n,m\}$ for
$n,m\ge1$. Every fixed row diverges as its column index grows, and every fixed column diverges
as its row index grows. The indices are shifted to start at $0$ here, so the entry with indices
$n,m$ is $(-1)^{n+m}/\min\{n+1,m+1\}$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.14(a), p. 244, https://www.jirka.org/ra/. -/
theorem not_tendsto_rows_and_columns_alternating :
    (∀ n : ℕ, ¬ ∃ L : ℝ, Tendsto (fun m : ℕ ↦
      (-1) ^ (n + m) / ((min (n + 1) (m + 1) : ℕ) : ℝ)) atTop (𝓝 L)) ∧
    (∀ m : ℕ, ¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦
      (-1) ^ (n + m) / ((min (n + 1) (m + 1) : ℕ) : ℝ)) atTop (𝓝 L)) := by
  refine ⟨fun n ⟨L, hL⟩ ↦ not_tendsto_osc_row n L hL, fun m ⟨L, hL⟩ ↦ ?_⟩
  refine not_tendsto_osc_row m L ?_
  refine hL.congr fun n ↦ ?_
  rw [osc_comm]
  rfl

/-- **The alternating double sequence has joint limit zero.** Let
$x_{n,m}=(-1)^{n+m}/\min\{n,m\}$ for $n,m\ge1$. Its joint limit is $0$: for every
$\varepsilon>0$ there is $M$ with $|x_{n,m}|<\varepsilon$ whenever $n,m\ge M$. The indices are
shifted to start at $0$ here, so the entry with indices $n,m$ is $(-1)^{n+m}/\min\{n+1,m+1\}$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.2.14(b), p. 244, https://www.jirka.org/ra/. -/
theorem tendsto_prod_alternating :
    Tendsto (fun p : ℕ × ℕ ↦ (-1) ^ (p.1 + p.2) / ((min (p.1 + 1) (p.2 + 1) : ℕ) : ℝ))
      (atTop ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  rw [prod_atTop_atTop_eq, eventually_atTop_prod_self']
  refine ⟨M, fun n hn m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity)]
  refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hM
  have : M + 1 ≤ min (n + 1) (m + 1) := le_min (by omega) (by omega)
  exact_mod_cast this

end Real
