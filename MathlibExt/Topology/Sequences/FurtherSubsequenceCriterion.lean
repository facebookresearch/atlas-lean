/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.IsBounded
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Further subsequences that converge to a prescribed point

All index selectors are strictly increasing. Failure of convergence leaves a subsequence
outside a neighborhood. Failure of boundedness in a pseudometric space gives a subsequence
whose distances from one point tend to infinity, independently of any candidate limit.
-/

public section

open Filter Set Topology Metric

namespace Subsequence

/-- **The further-subsequence test for a prescribed limit.** In a topological space $X$,
a sequence $(u_n)_{n\ge0}$ tends to $a\in X$ if and only if for each strictly increasing
map $i:\mathbb N\to\mathbb N$ there is a strictly increasing $j:\mathbb N\to\mathbb N$
with $u_{i(j(k))}\to a$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §7.3, Exercise 7.3.13, p. 278, and §2.3,
Exercise 2.3.11, p. 82, https://www.jirka.org/ra/. The former states the equivalence for
metric spaces; the arbitrary topological space formulation is derived here. -/
theorem tendsto_iff_all_subseq_have_further_subseq {X : Type*} [TopologicalSpace X]
    (u : ℕ → X) (a : X) : Tendsto u atTop (𝓝 a) ↔ ∀ i : ℕ → ℕ, StrictMono i →
      ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (fun k ↦ u (i (j k))) atTop (𝓝 a) := by
  constructor
  · intro hu i hi
    exact ⟨id, strictMono_id, hu.comp hi.tendsto_atTop⟩
  · intro h
    refine tendsto_atTop'.mpr fun s hs ↦ ?_
    by_contra! bad
    obtain ⟨i, hi, hout⟩ := Nat.exists_strictMono_subsequence (P := fun n ↦ u n ∉ s) (by
      intro N
      obtain ⟨m, hm, hbad⟩ := bad (N + 1)
      exact ⟨m, hm, hbad⟩)
    obtain ⟨j, _, hj⟩ := h i hi
    obtain ⟨k, hk⟩ := (hj.eventually hs).exists
    exact hout (j k) hk

/-- **Escape from every bounded ball along a subsequence.** In a pseudometric space
$(X,d)$ fix $a\in X$. A sequence $(u_n)_{n\ge0}$ has unbounded range if and only if there
is a strictly increasing $i:\mathbb N\to\mathbb N$ such that $k<d(u_{i(k)},a)$ for every
nonnegative integer $k$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.3, Exercise 2.3.11(a), p. 82,
https://www.jirka.org/ra/. The exercise asks for boundedness of a real sequence under a
further-subsequence hypothesis. This quantitative pseudometric criterion is derived here. -/
theorem unbounded_range_iff_exists_strictMono_dist_gt {α : Type*} [PseudoMetricSpace α]
    (u : ℕ → α) (a : α) : ¬ Bornology.IsBounded (range u) ↔
      ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ k : ℕ, (k : ℝ) < dist (u (i k)) a := by
  classical
  constructor
  · intro hub
    have far (t N : ℕ) : ∃ n ≥ N, (t : ℝ) < dist (u n) a := by
      by_contra! h
      have hev : ∀ᶠ n in atTop, dist (u n) a ≤ (t : ℝ) := eventually_atTop.mpr ⟨N, h⟩
      obtain ⟨C, hC⟩ := (isBoundedUnder_of_eventually_le hev).bddAbove_range
      exact hub ((isBounded_iff_subset_closedBall a).mpr ⟨C, by
        rintro _ ⟨n, rfl⟩
        exact hC (mem_range_self n)⟩)
    choose idx hidx hdist using far
    let i : ℕ → ℕ := Nat.rec (idx 0 0) (fun k last ↦ idx (k + 1) (last + 1))
    refine ⟨i, strictMono_nat_of_lt_succ (fun k ↦ hidx (k + 1) (i k + 1)), fun k ↦ ?_⟩
    cases k with
    | zero => exact hdist 0 0
    | succ k => exact hdist (k + 1) (i k + 1)
  · rintro ⟨i, _, hi⟩ hb
    obtain ⟨C, hC⟩ := (isBounded_iff_subset_closedBall a).mp hb
    obtain ⟨n, hn⟩ := exists_nat_gt C
    exact (hn.trans (hi n)).not_ge (hC (mem_range_self (i n)))

/-- **Boundedness and convergence from the further-subsequence hypothesis.** Let
$(u_n)_{n\ge0}$ be a sequence in a pseudometric space $(X,d)$ and let $a\in X$. Suppose
that for every strictly increasing map $i:\mathbb N\to\mathbb N$, some strictly increasing
$j:\mathbb N\to\mathbb N$ has $u_{i(j(k))}\to a$. Then the range of $u$ is bounded and
$u_n\to a$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §2.3, Exercise 2.3.11(a,b), p. 82, and §7.3,
Exercise 7.3.13, p. 278, https://www.jirka.org/ra/. The two conclusions are asked for real
sequences; their extension to pseudometric spaces is derived here. -/
theorem bounded_and_tendsto_of_further_subsequences {X : Type*} [PseudoMetricSpace X]
    (u : ℕ → X) (a : X) (h : ∀ i : ℕ → ℕ, StrictMono i → ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (fun k ↦ u (i (j k))) atTop (𝓝 a)) :
    Bornology.IsBounded (range u) ∧ Tendsto u atTop (𝓝 a) := by
  refine ⟨?_, (tendsto_iff_all_subseq_have_further_subseq u a).mpr h⟩
  by_contra unbounded
  obtain ⟨i, hi, far⟩ := (unbounded_range_iff_exists_strictMono_dist_gt u a).mp unbounded
  obtain ⟨j, hj, hlim⟩ := h i hi
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  have hk : 1 ≤ j (N + 1) := le_trans (Nat.succ_le_succ (Nat.zero_le N)) (hj.id_le (N + 1))
  have hk' : (1 : ℝ) ≤ (j (N + 1) : ℕ) := by exact_mod_cast hk
  exact (hk'.trans_lt (far (j (N + 1)))).not_ge (hN (N + 1) (Nat.le_succ N)).le

end Subsequence
