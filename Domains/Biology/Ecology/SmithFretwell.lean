/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The Smith–Fretwell optimal offspring size

A parent with reproductive budget `R > 0` makes `R / s` offspring of size (investment) `s > 0`,
treating their number as continuous, and an offspring of size `s` has fitness `f(s)`, for a
function `f : ℝ → ℝ`. Parental fitness is `W(s) = (R / s) f(s)` (`parentalFitness R f s`).

For every real `R`, every `f : ℝ → ℝ` and every real `s`, `W(s) = R (f(s) / s)`. So, for `R > 0`
and `s* > 0`, the size `s*` maximizes `W` over `s > 0` if and only if it maximizes `f(s) / s`, the
slope of the line from the origin to the point `(s, f(s))`, over `s > 0`: the optimal sizes do
not depend on `R`. If, moreover, `f` is differentiable at such a maximizer `s*`, then `s*` is a
local maximum of `f(s) / s`, whose derivative `(f'(s*) s* - f(s*)) / s*²` at `s*` must vanish,
so `f'(s*) = f(s*) / s*`: the line through the origin and `(s*, f(s*))` is tangent to the graph
of `f` at `s*`.

## Main definitions

* `parentalFitness R f s`: the parental fitness `R / s * f s`, for real `R` and `s` and
  `f : ℝ → ℝ` (`0` at `s = 0`, as `R / 0 = 0`).

## Main results

* `isMaxOn_iff_div`: for `R > 0`, `f : ℝ → ℝ` and `s* > 0`, the size `s*` maximizes
  `parentalFitness R f` over `s > 0` if and only if it maximizes `f(s) / s` over `s > 0`.
* `deriv_eq_div_of_isMaxOn`: for `R > 0` and `f : ℝ → ℝ`, if `s* > 0` maximizes
  `parentalFitness R f` over `s > 0` and `f` is differentiable at `s*`, then
  `f'(s*) = f(s*) / s*`.

## References

* C. C. Smith and S. D. Fretwell, *The optimal balance between size and number of offspring*,
  The American Naturalist **108** (1974), 499–506. https://doi.org/10.1086/282929
* C. C. Smith, *A rare agreement*, This Week's Citation Classic commentary on Smith and
  Fretwell (1974), Current Contents no. 7 (12 February 1990).
  https://garfield.library.upenn.edu/classics1990/A1990CL56200001.pdf

The text of Smith and Fretwell (1974) is not open access. The docstrings credit it only for the
model, as its abstract describes it, and Smith (1990) for what that commentary states; the
formula for `W` is this module's reading of the model, and both theorems are derived here.
-/

@[expose] public section

namespace Domains.Biology.Ecology.SmithFretwell

/-- **Parental fitness.** For real `R` and `s` and `f : ℝ → ℝ`,
`parentalFitness R f s = R / s * f s`, where `R / 0 = 0`: the parental fitness
`W(s) = (R / s) f(s)` with budget `R` and offspring fitness `f`.

Source: Smith and Fretwell (1974), for the model relating the energy expended per offspring, the
fitness of offspring and parental fitness, as its abstract describes it. -/
noncomputable def parentalFitness (R : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ := R / s * f s

/-- **The optimal size does not depend on the budget.** Let `R > 0` and let `f : ℝ → ℝ` be any
function. A size `s* > 0` maximizes parental fitness
`W(s) = (R / s) f(s)` over all `s > 0` if and only if it maximizes `f(s) / s` over all `s > 0`.

Source: Smith and Fretwell (1974), for the model; Smith (1990) states that for any given
environmental situation there is one optimal amount of resource for a parent to expend on each
offspring. Derived here: the equivalence, for any `f`. -/
theorem isMaxOn_iff_div (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ) (ss : ℝ) (_hss : 0 < ss) :
    (∀ s : ℝ, 0 < s → parentalFitness R f s ≤ parentalFitness R f ss) ↔
      ∀ s : ℝ, 0 < s → f s / s ≤ f ss / ss := by
  -- `W(s) = R (f(s) / s)` for every real `s`, and multiplying by `R > 0` preserves order.
  simp only [parentalFitness, mul_comm_div R, mul_le_mul_iff_of_pos_left hR]

/-- **The Smith–Fretwell tangency condition.** Let `R > 0` and let `f : ℝ → ℝ` be any function. If
`s* > 0` maximizes parental fitness `W(s) = (R / s) f(s)` over all `s > 0`, and `f` is
differentiable at `s*`, then `f'(s*) = f(s*) / s*`.

Source: Smith and Fretwell (1974), for the model; Smith (1990) states that a straight line through
the origin is tangent to the offspring fitness curve at the optimal effort per offspring. Derived
here: `f'(s*) = f(s*) / s*` at a maximizer `s* > 0` of `W` over all `s > 0`, for any `f`
differentiable at `s*`. -/
theorem deriv_eq_div_of_isMaxOn (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ) (ss : ℝ)
    (hss : 0 < ss) (hmax : ∀ s : ℝ, 0 < s → parentalFitness R f s ≤ parentalFitness R f ss)
    (hf : DifferentiableAt ℝ f ss) :
    deriv f ss = f ss / ss := by
  have hloc : IsLocalMax (fun s => f s / s) ss :=
    Filter.eventually_of_mem (Ioi_mem_nhds hss) ((isMaxOn_iff_div R hR f ss hss).1 hmax)
  have h := hloc.hasDerivAt_eq_zero (hf.hasDerivAt.fun_div (hasDerivAt_id' ss) hss.ne')
  field_simp at h ⊢
  linarith

end Domains.Biology.Ecology.SmithFretwell
