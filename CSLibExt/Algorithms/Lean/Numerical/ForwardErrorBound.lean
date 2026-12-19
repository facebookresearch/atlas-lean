/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Forward error bounded by condition times backward error

If the computed value `f̂ x` equals `f (x + Δx)` for a perturbation `Δx` of norm at most `η`, and
`f` changes by at most `κ ‖d‖` under every admissible perturbation `d` of norm at most `η`, then
the forward error `‖f̂ x - f x‖` is at most `κ η`: take `d = Δx`. The relative version divides by
`‖f x‖` and measures perturbations relative to `‖x‖`.

Source: D. Bindel, CS 4220 lecture notes, review and introduction, Cornell University,
Spring 2023, <https://www.cs.cornell.edu/courses/cs4220/2023sp/lec/review.pdf>, Section 1.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Numerical

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Forward error bounded by condition times backward error.** Let `f, f̂ : E → F` be maps
between normed groups, `D ⊆ E` a domain, `x ∈ E` and `η ≥ 0`, and let `Δx` witness a backward
error at most `η`: `‖Δx‖ ≤ η`, `x + Δx ∈ D` and `f̂ x = f (x + Δx)`.

1. If `κ ≥ 0` and `‖f (x + d) - f x‖ ≤ κ ‖d‖` for every `d` with `‖d‖ ≤ η` and `x + d ∈ D`, then
   `‖f̂ x - f x‖ ≤ κ η`.
2. Relatively: if `x ≠ 0`, `f x ≠ 0`, `‖Δx‖ ≤ η ‖x‖`, `κ ≥ 0` and
   `‖f (x + d) - f x‖ / ‖f x‖ ≤ κ ‖d‖ / ‖x‖` for every `d` with `‖d‖ ≤ η ‖x‖` and
   `x + d ∈ D`, then `‖f̂ x - f x‖ / ‖f x‖ ≤ κ η`.

The hypothesis `f x ≠ 0` of part 2 is the source's, so that the relative error is defined; with
Lean's convention `a / 0 = 0` the bound also holds without it, and the proof does not use it.

Source: D. Bindel, CS 4220 lecture notes, review and introduction, Cornell University,
Spring 2023, <https://www.cs.cornell.edu/courses/cs4220/2023sp/lec/review.pdf>, Section 1. -/
theorem forwardError_le_condition_mul_backwardError (f fhat : E → F) (D : Set E) (x Δx : E)
    (η κ : ℝ) (hκ : 0 ≤ κ) (hD : x + Δx ∈ D) (hfhat : fhat x = f (x + Δx)) :
    (‖Δx‖ ≤ η → (∀ d, ‖d‖ ≤ η → x + d ∈ D → ‖f (x + d) - f x‖ ≤ κ * ‖d‖) →
        ‖fhat x - f x‖ ≤ κ * η) ∧
      (x ≠ 0 → f x ≠ 0 → ‖Δx‖ ≤ η * ‖x‖ →
        (∀ d, ‖d‖ ≤ η * ‖x‖ → x + d ∈ D → ‖f (x + d) - f x‖ / ‖f x‖ ≤ κ * ‖d‖ / ‖x‖) →
          ‖fhat x - f x‖ / ‖f x‖ ≤ κ * η) := by
  refine ⟨fun hΔ hcond => ?_, fun hx _ hΔ hcond => ?_⟩
  · rw [hfhat]
    exact (hcond Δx hΔ hD).trans (mul_le_mul_of_nonneg_left hΔ hκ)
  · rw [hfhat]
    refine (hcond Δx hΔ hD).trans ?_
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hxpos).mpr hΔ) hκ

end Cslib.Algorithms.Lean.Numerical
