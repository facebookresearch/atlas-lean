/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.AlignmentFilterLowerBound
import Batteries.Util.ProofWanted

/-!
# The integer element distinctness lower bound

Lubiw and Rácz proved that bounded-order algebraic decision trees deciding element distinctness
for all integer inputs have height `Ω(n log n)`. The proved reduction
`Cslib.Algorithms.Lean.Geometry.AlignmentFilterLowerBound.le_height_of_decidesAllGood`
transfers any such bound to trees deciding whether every alignment segment is good, as in the
proof of Theorem 2 of Jain, Koren, Dilthey, Phillippy and Aluru (2018).

The statement fixes the order `d ≥ 1` and asks for a constant `c > 0` and a threshold `N₀` such
that every tree of order `d` on `n ≥ N₀` real coordinates, `n ≥ 1`, deciding integer element
distinctness has height at least `c * n * Real.log n`.

## References

* A. Lubiw and A. Rácz, "A lower bound for the integer element distinctness problem",
  Information and Computation 94(1) (1991), 83–92, Theorem 1,
  <https://doi.org/10.1016/0890-5401(91)90034-Y>.
* C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for
  computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.2.3,
  Theorem 2 and its proof, <https://doi.org/10.1093/bioinformatics/bty597>.
-/

namespace WantedExt.Algorithms.Lean.Geometry.IntegerElementDistinctnessWanted

open Cslib.Algorithms.Lean.Geometry Cslib.Algorithms.Lean.Geometry.AlignmentFilterLowerBound

/-- **Integer element distinctness needs `Ω(n log n)` tests.** For every order `d ≥ 1` there are
a real `c > 0` and a natural `N₀` such that for every `n ≥ N₀` with `n ≥ 1`, every algebraic
decision tree of order `d` on `n` real coordinates that decides integer element distinctness
has height at least `c * n * Real.log n`.

Source: A. Lubiw and A. Rácz, "A lower bound for the integer element distinctness problem",
Information and Computation 94(1) (1991), 83–92, Theorem 1 (p. 84),
<https://doi.org/10.1016/0890-5401(91)90034-Y>. -/
theorem_wanted exists_le_height_of_decidesIntegerDistinctness (d : ℕ) [NeZero d] :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree n d),
      DecidesIntegerDistinctness T → c * n * Real.log n ≤ T.height

end WantedExt.Algorithms.Lean.Geometry.IntegerElementDistinctnessWanted
