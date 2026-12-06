/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Polynomial.DividedDifferences

public section

namespace Lagrange

/-- For the nonempty tuple of distinct real nodes `x₀, …, xₙ` and any real function `f`,
the final divided difference is `∑ j, f (x j) / ∏ k ≠ j, (x j - x k)` and is unchanged
by every permutation of the nodes. It is the coefficient of `X^n` in the interpolating
polynomial of degree at most `n`, including when that polynomial has degree below `n`.

Source: Doron Levy, *Introduction to Numerical Analysis*, University of Maryland,
January 4, 2021, §3.5, item 3, formula (3.22), and the remark on node order in §3.7.
<https://www.math.umd.edu/~dlevy/resources/notes.pdf> -/
public theorem_wanted dividedDifferences_last_eq_sum_and_comp_perm {n : ℕ}
    (x : Fin (n + 1) → ℝ) (hx : Function.Injective x) (f : ℝ → ℝ) :
    (dividedDifferences x hx f).val (Fin.last n) =
      (∑ j : Fin (n + 1), f (x j) /
        ∏ k ∈ (Finset.univ : Finset (Fin (n + 1))).erase j, (x j - x k)) ∧
    ∀ e : Equiv.Perm (Fin (n + 1)),
      (dividedDifferences (x ∘ e) (hx.comp e.injective) f).val (Fin.last n) =
        (dividedDifferences x hx f).val (Fin.last n)

end Lagrange
