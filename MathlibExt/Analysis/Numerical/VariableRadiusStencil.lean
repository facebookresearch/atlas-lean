/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Analysis.Numerical.CFL

/-!
# Locality of stencils with varying radii

Locality radii add under composition. In a chronological sequence of updates,
the radius of the influence window is bounded by the sum of the radii of the
steps already taken. The shift laws allow integer grids and periodic grids.

The fixed-radius background is R. J. LeVeque, AMath 574 (January 19, 2011),
[lecture 5](https://faculty.washington.edu/rjl/classes/hyperbolic2013/am574w2011/am574lecture5nup3.pdf),
slide on the numerical domain of dependence. The sum bound is derived below.
-/

public section

open scoped BigOperators

namespace MathlibExt.Numerical.CFL

variable {ι V : Type*}

/-- Composing two local stencils gives a local stencil with radius bounded by
the sum of their radii, even when the updates use different radii. -/
theorem isLocalStencil_comp_add (shift : ι → ℤ → ι)
    (shift_add : ∀ j k l, shift (shift j k) l = shift j (k + l))
    {r s : ℕ} {first second : (ι → V) → ι → V}
    (hFirst : IsLocalStencil shift r first) (hSecond : IsLocalStencil shift s second) :
    IsLocalStencil shift (r + s) (fun u => second (first u)) := by
  intro u v j agree
  apply hSecond (first u) (first v) j
  intro k hk
  apply hFirst u v (shift j k)
  intro l hl
  rw [shift_add]
  apply agree
  calc
    |k + l| ≤ |k| + |l| := abs_add_le k l
    _ ≤ (s : ℤ) + (r : ℤ) := add_le_add hk hl
    _ = ((r + s : ℕ) : ℤ) := by rw [Nat.cast_add, add_comm]

/-- After `n` updates with possibly different radii, agreement of the initial data
out to the sum of the first `n` radii suffices for agreement at the output site. -/
theorem advance_isLocalStencil_sum (shift : ι → ℤ → ι)
    (shift_zero : ∀ j, shift j 0 = j)
    (shift_add : ∀ j k l, shift (shift j k) l = shift j (k + l))
    (radius : ℕ → ℕ) (step : ℕ → (ι → V) → ι → V)
    (locality : ∀ m, IsLocalStencil shift (radius m) (step m)) (n : ℕ) :
    IsLocalStencil shift (∑ m ∈ Finset.range n, radius m) (advance step n) := by
  induction n with
  | zero =>
    intro u v j agree
    simpa only [advance, shift_zero] using agree 0 (by simp)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change IsLocalStencil shift ((∑ m ∈ Finset.range n, radius m) + radius n)
      (fun u => step n (advance step n u))
    exact isLocalStencil_comp_add shift shift_add ih (locality n)

end MathlibExt.Numerical.CFL
