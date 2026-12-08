/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tannery's theorem for sums of growing length

Tannery's theorem (`tendsto_tsum_of_dominated_convergence`) passes a limit through a series whose
terms are dominated by a summable sequence. This file gives its form for finite sums whose number
of terms tends to infinity: if `F x k → g k` along a filter for every `k`, the number of terms
`n x` tends to infinity, and eventually `‖F x k‖ ≤ bound k` for all `k < n x` with `bound`
summable, then `∑_{k < n x} F x k → ∑' k, g k`.

## Main results

* `tendsto_sum_range_of_dominated_convergence`: Tannery's theorem for the sums
  `∑_{k < n x} F x k`, with `n x → ∞`, in a complete normed additive group.
* `tendsto_sum_range_of_le_geometric`: the same for real terms with the geometric bound
  `|F x k| ≤ C r ^ k`, `0 ≤ r < 1`.
-/

@[expose] public section

open Filter Topology Finset

namespace MathlibExt.Analysis.Series

/-- **Tannery's theorem for sums of growing length.** Let `G` be a complete normed additive group,
`𝓕` a filter on `α`, `F : α → ℕ → G`, `g : ℕ → G`, `n : α → ℕ` and `bound : ℕ → ℝ`. If `bound` is
summable, `n x → ∞` along `𝓕`, `F x k → g k` along `𝓕` for every `k`, and eventually along `𝓕`
`‖F x k‖ ≤ bound k` for all `k < n x`, then `∑_{k < n x} F x k → ∑' k, g k` along `𝓕`.

Source: derived here from Tannery's theorem, `tendsto_tsum_of_dominated_convergence`. -/
theorem tendsto_sum_range_of_dominated_convergence {α G : Type*} {𝓕 : Filter α}
    [NormedAddCommGroup G] [CompleteSpace G] {F : α → ℕ → G} {g : ℕ → G} {n : α → ℕ}
    {bound : ℕ → ℝ} (h_sum : Summable bound) (hn : Tendsto n 𝓕 atTop)
    (hF : ∀ k, Tendsto (fun x => F x k) 𝓕 (𝓝 (g k)))
    (h_bound : ∀ᶠ x in 𝓕, ∀ k < n x, ‖F x k‖ ≤ bound k) :
    Tendsto (fun x => ∑ k ∈ range (n x), F x k) 𝓕 (𝓝 (∑' k, g k)) := by
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓕) (bound := fun k => |bound k|)
    (f := fun x k => if k < n x then F x k else 0) (g := g) h_sum.abs (fun k => by
      refine (hF k).congr' ?_
      filter_upwards [hn.eventually_gt_atTop k] with x hx
      simp [hx]) (by
      filter_upwards [h_bound] with x hx k
      split_ifs with hk
      · exact (hx k hk).trans (le_abs_self _)
      · simp)
  refine key.congr fun x => ?_
  rw [tsum_eq_sum (s := range (n x)) (fun k hk => by
    rw [mem_range] at hk
    simp [hk])]
  exact sum_congr rfl fun k hk => by simp [mem_range.1 hk]

/-- **Tannery's theorem for sums of growing length, with a geometric bound.** Let `𝓕` be a filter
on `α`, `F : α → ℕ → ℝ`, `g : ℕ → ℝ`, `n : α → ℕ`, `C : ℝ` and `0 ≤ r < 1`. If `n x → ∞` along `𝓕`,
`F x k → g k` along `𝓕` for every `k`, and eventually along `𝓕` `|F x k| ≤ C r ^ k` for all
`k < n x`, then `∑_{k < n x} F x k → ∑' k, g k` along `𝓕`.

Source: derived here from `tendsto_sum_range_of_dominated_convergence`. -/
theorem tendsto_sum_range_of_le_geometric {α : Type*} {𝓕 : Filter α} {F : α → ℕ → ℝ}
    {g : ℕ → ℝ} {n : α → ℕ} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hn : Tendsto n 𝓕 atTop)
    (hF : ∀ k, Tendsto (fun x => F x k) 𝓕 (𝓝 (g k)))
    (h_bound : ∀ᶠ x in 𝓕, ∀ k < n x, |F x k| ≤ C * r ^ k) :
    Tendsto (fun x => ∑ k ∈ range (n x), F x k) 𝓕 (𝓝 (∑' k, g k)) :=
  tendsto_sum_range_of_dominated_convergence ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
    hn hF (by simpa only [Real.norm_eq_abs] using h_bound)

end MathlibExt.Analysis.Series
