/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.CFL
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Directional locality of explicit stencils

Bound the offsets read by an update using an interval with independent signed endpoints.
Composing updates adds the left and right endpoints separately. After several chronological
updates, the endpoints are the sums of the corresponding step endpoints. Unlike a symmetric
radius bound, this can distinguish a pure shift or a one-sided dependency window.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Numerical.CFL

variable {ι V : Type*}

/-- An update depends only on shifts between `lo` and `hi`, inclusive. Neither endpoint is
required to be zero, and the interval need not contain the output site. -/
def IsIntervalLocalStencil (shift : ι → ℤ → ι) (lo hi : ℤ)
    (step : (ι → V) → ι → V) : Prop :=
  ∀ (u v : ι → V) (j : ι),
    (∀ k : ℤ, lo ≤ k → k ≤ hi → u (shift j k) = v (shift j k)) → step u j = step v j

/-- Putting one local update after another adds their lower and upper offset bounds. -/
theorem IsIntervalLocalStencil.comp {shift : ι → ℤ → ι}
    (shift_add : ∀ j k l, shift (shift j k) l = shift j (k + l))
    {lo₁ hi₁ lo₂ hi₂ : ℤ} {outer inner : (ι → V) → ι → V}
    (ho : IsIntervalLocalStencil shift lo₁ hi₁ outer)
    (hi : IsIntervalLocalStencil shift lo₂ hi₂ inner) :
    IsIntervalLocalStencil shift (lo₁ + lo₂) (hi₁ + hi₂) (outer ∘ inner) := by
  intro u v j agree
  apply ho (inner u) (inner v) j
  intro k hk₁ hk₂
  apply hi u v (shift j k)
  intro l hl₁ hl₂
  rw [shift_add]
  exact agree (k + l) (add_le_add hk₁ hl₁) (add_le_add hk₂ hl₂)

/-- The dependency interval of `advance` is bounded by the sums of the endpoints for the
first `n` updates. At `n = 0` the interval is the singleton offset zero. -/
theorem advance_isIntervalLocalStencil (shift : ι → ℤ → ι)
    (shift_zero : ∀ j, shift j 0 = j)
    (shift_add : ∀ j k l, shift (shift j k) l = shift j (k + l))
    (step : ℕ → (ι → V) → ι → V) (lo hi : ℕ → ℤ)
    (locality : ∀ m, IsIntervalLocalStencil shift (lo m) (hi m) (step m)) (n : ℕ) :
    IsIntervalLocalStencil shift (∑ m ∈ Finset.range n, lo m)
      (∑ m ∈ Finset.range n, hi m) (advance step n) := by
  induction n with
  | zero =>
    intro u v j agree
    simpa only [advance, shift_zero] using agree 0 (by simp) (by simp)
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_comm _ (lo n), add_comm _ (hi n)]
    exact (locality n).comp shift_add ih

end MathlibExt.Numerical.CFL
