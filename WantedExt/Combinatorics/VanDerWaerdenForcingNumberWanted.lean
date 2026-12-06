/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Lattice.Nat

namespace MathlibExt.Combinatorics.VanDerWaerdenForcingNumberWanted

/-- Every coloring of the natural numbers with `r` colors has a monochromatic `k`-term
arithmetic progression with positive step and endpoint strictly below `N`. The interval starts
at zero, and `k - 1` uses truncated natural subtraction. -/
public def ForcesProgression (r k N : ℕ) : Prop :=
  ∀ c : ℕ → Fin r, ∃ a d : ℕ,
    0 < d ∧ a + (k - 1) * d < N ∧ ∀ j < k, c (a + j * d) = c a

/-- The positive sizes that force a monochromatic progression. -/
public def positiveForcingSizes (r k : ℕ) : Set ℕ :=
  {N : ℕ | 0 < N ∧ ForcesProgression r k N}

/-- The natural infimum of the positive forcing sizes. -/
public noncomputable def vanDerWaerdenNumber (r k : ℕ) : ℕ :=
  sInf (positiveForcingSizes r k)

/-- **Van der Waerden forcing number for intervals starting at zero.** For all natural numbers
`r` and `k`, `W(r,k)` is the natural infimum of the positive sizes `N` such that every coloring
`c : ℕ → Fin r` admits naturals `a,d` with `0 < d`, `a + (k - 1) * d < N`, and
`c (a + j * d) = c a` for every natural `j < k`. Subtraction is truncated, and no positivity
assumption is imposed on `r` or `k`.

If the set of positive forcing sizes is nonempty, its infimum is its least element. If the set
is empty, the infimum is zero, without any assertion of attainment. Equivalently, `W(r,k) = N`
exactly when `N` is the least positive forcing size or the set is empty and `N = 0`.

Source: OpenAI, [Progressions and natural infimum, `Model.lean`, lines 9–21](
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/ProgressionColoring/Model.lean#L9-L21). -/
public theorem_wanted vanDerWaerdenNumber_eq_iff (r k N : ℕ) :
  vanDerWaerdenNumber r k = N ↔
    IsLeast (positiveForcingSizes r k) N ∨ (positiveForcingSizes r k = ∅ ∧ N = 0)

end MathlibExt.Combinatorics.VanDerWaerdenForcingNumberWanted
