/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# Deterministic descent with summable errors

If `a (n + 1) + d n ≤ a n + e n`, a finite prefix of the dissipation
`d` is paid for by the initial energy and the errors in that prefix.
For nonnegative energy, dissipation, and summable nonnegative errors,
the dissipation is summable and the energy converges. The limiting
energy remains in the final budget inequality.
-/

public section

open Filter Topology BigOperators

/-- Telescope a one-step dissipation inequality, retaining the energy at the final index. -/
theorem dissipation_sum_range_le_of_additive_step (a d e : ℕ → ℝ)
    (step : ∀ n, a (n + 1) + d n ≤ a n + e n) (n : ℕ) :
    a n + (∑ k ∈ Finset.range n, d k) ≤ a 0 + (∑ k ∈ Finset.range n, e k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    linarith [step n, ih]

/-- Nonnegative dissipation is summable when nonnegative errors are summable and energy
is bounded below by zero. -/
theorem summable_dissipation_of_additive_step (a d e : ℕ → ℝ)
    (energy : ∀ n, 0 ≤ a n) (dissipation : ∀ n, 0 ≤ d n) (errors : ∀ n, 0 ≤ e n)
    (he : Summable e) (step : ∀ n, a (n + 1) + d n ≤ a n + e n) : Summable d := by
  apply summable_of_sum_range_le dissipation (c := a 0 + ∑' k, e k)
  intro n
  calc
    (∑ k ∈ Finset.range n, d k) ≤ a n + (∑ k ∈ Finset.range n, d k) := by
      linarith [energy n]
    _ ≤ a 0 + (∑ k ∈ Finset.range n, e k) :=
      dissipation_sum_range_le_of_additive_step a d e step n
    _ ≤ a 0 + ∑' k, e k :=
      add_le_add (le_refl _) (he.sum_le_tsum (Finset.range n) (fun k _ ↦ errors k))

/-- The energy has a nonnegative limit, and that limit plus total dissipation is
at most the initial energy plus total errors. -/
theorem exists_limit_and_summable_dissipation_of_additive_step (a d e : ℕ → ℝ)
    (energy : ∀ n, 0 ≤ a n) (dissipation : ∀ n, 0 ≤ d n) (errors : ∀ n, 0 ≤ e n)
    (he : Summable e) (step : ∀ n, a (n + 1) + d n ≤ a n + e n) :
    Summable d ∧ ∃ l : ℝ, 0 ≤ l ∧ Tendsto a atTop (𝓝 l) ∧
      l + (∑' k, d k) ≤ a 0 + (∑' k, e k) := by
  have hd := summable_dissipation_of_additive_step a d e energy dissipation errors he step
  let totalError (n : ℕ) := ∑ k ∈ Finset.range n, e k
  let corrected (n : ℕ) := a n - totalError n
  have anti : Antitone corrected := antitone_nat_of_succ_le (by
    intro n
    change a (n + 1) - (∑ k ∈ Finset.range (n + 1), e k) ≤
      a n - (∑ k ∈ Finset.range n, e k)
    rw [Finset.sum_range_succ]
    linarith [step n, dissipation n])
  have lower : BddBelow (Set.range corrected) := by
    refine ⟨-(∑' k, e k), ?_⟩
    rintro _ ⟨n, rfl⟩
    have bounded := he.sum_le_tsum (Finset.range n) (fun k _ ↦ errors k)
    change -(∑' k, e k) ≤ a n - (∑ k ∈ Finset.range n, e k)
    linarith [bounded, energy n]
  have hc := tendsto_atTop_ciInf anti lower
  have hsum := he.hasSum.tendsto_sum_nat
  let l := (⨅ n, corrected n) + ∑' k, e k
  have hl : Tendsto a atTop (𝓝 l) := by
    simpa only [l, corrected, totalError, sub_add_cancel] using hc.add hsum
  have hzero : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hlNonneg := le_of_tendsto_of_tendsto hzero hl (Eventually.of_forall energy)
  refine ⟨hd, l, hlNonneg, hl, ?_⟩
  exact le_of_tendsto_of_tendsto (hl.add hd.hasSum.tendsto_sum_nat)
    (tendsto_const_nhds.add hsum) (Eventually.of_forall
      (dissipation_sum_range_le_of_additive_step a d e step))
