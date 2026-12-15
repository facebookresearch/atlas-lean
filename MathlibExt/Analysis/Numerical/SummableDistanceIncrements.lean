/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Convergence from late visits under a distance-increment bound

An upper bound on each increase in distance to a point telescopes into a
difference of error partial sums. If these partial sums converge, the
remaining increase after a late visit to a small ball stays small. Thus
arbitrarily late visits to every ball imply convergence. The errors can
be signed, and the space need not be complete.
-/

public section

open Filter Topology BigOperators

variable {X : Type*} [PseudoMetricSpace X]

/-- A finite interval of distance increases is bounded by the difference of error partial sums. -/
theorem dist_le_add_partialSum_sub_of_step (u : ℕ → X) (p : X) (e : ℕ → ℝ)
    (step : ∀ k, dist (u (k + 1)) p ≤ dist (u k) p + e k) {m n : ℕ} (hmn : m ≤ n) :
    dist (u n) p ≤ dist (u m) p +
      ((∑ k ∈ Finset.range n, e k) - (∑ k ∈ Finset.range m, e k)) := by
  let s (k : ℕ) := ∑ i ∈ Finset.range k, e i
  change dist (u n) p ≤ dist (u m) p + (s n - s m)
  refine Nat.le_induction
    (motive := fun k _ ↦ dist (u k) p ≤ dist (u m) p + (s k - s m)) (by simp) ?_ n hmn
  intro k _ ih
  have next : s (k + 1) = s k + e k := Finset.sum_range_succ e k
  rw [next]
  linarith [step k, ih]

/-- With convergent error partial sums, arbitrarily late visits to every ball around `p`
force convergence of the whole sequence. -/
theorem tendsto_of_frequent_near_of_distance_increments (u : ℕ → X) (p : X) (e : ℕ → ℝ)
    (step : ∀ k, dist (u (k + 1)) p ≤ dist (u k) p + e k) {s : ℝ}
    (errors : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, e k) atTop (𝓝 s))
    (near : ∀ ε > 0, ∀ N, ∃ m ≥ N, dist (u m) p < ε) : Tendsto u atTop (𝓝 p) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hthird : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp errors (ε / 3) hthird
  obtain ⟨m, hm, close⟩ := near (ε / 3) hthird N
  refine ⟨m, ?_⟩
  intro n hn
  have partialM := hN m hm
  have partialN := hN n (hm.trans hn)
  rw [Real.dist_eq, abs_lt] at partialM partialN
  have bound := dist_le_add_partialSum_sub_of_step u p e step hn
  linarith [partialM.1, partialN.2, close, bound]

/-- It is enough that a sequence sampled at cofinal indices tends to `p`. -/
theorem tendsto_of_cofinal_subsequence_of_distance_increments (u : ℕ → X) (p : X) (e : ℕ → ℝ)
    (step : ∀ k, dist (u (k + 1)) p ≤ dist (u k) p + e k) {s : ℝ}
    (errors : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, e k) atTop (𝓝 s)) (φ : ℕ → ℕ)
    (cofinal : Tendsto φ atTop atTop) (subseq : Tendsto (fun n ↦ u (φ n)) atTop (𝓝 p)) :
    Tendsto u atTop (𝓝 p) := by
  apply tendsto_of_frequent_near_of_distance_increments u p e step errors
  intro ε hε N
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp subseq ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_atTop.mp cofinal N)
  exact ⟨φ (max K M), hK _ (le_max_left _ _), hM _ (le_max_right _ _)⟩

/-- Summability of the real errors is a sufficient condition on the distance increments. -/
theorem tendsto_of_cofinal_subsequence_of_summable_distance_increments
    (u : ℕ → X) (p : X) (e : ℕ → ℝ) (step : ∀ k, dist (u (k + 1)) p ≤ dist (u k) p + e k)
    (errors : Summable e) (φ : ℕ → ℕ) (cofinal : Tendsto φ atTop atTop)
    (subseq : Tendsto (fun n ↦ u (φ n)) atTop (𝓝 p)) : Tendsto u atTop (𝓝 p) :=
  tendsto_of_cofinal_subsequence_of_distance_increments u p e step
    errors.hasSum.tendsto_sum_nat φ cofinal subseq
