/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacementExtremelyLuckyUnluckyCar

/-!
# Tests for unlucky cars of an extremely lucky Stirling permutation

The word `133221` has three unlucky cars. These applications check their first,
interior, and last ranks, including both the preference and displacement.

## References

L. Colmenarejo, A. Dawkins, J. Elder, P. E. Harris, K. J. Harry,
S. Kara, D. Smith, and B. E. Tenner, *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7
(arXiv:2403.03280).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.StirlingLuckyDisplacementExtremelyLuckyUnluckyCar

open MetaMathlibExt

private def word : Fin (2 * 3) → ℕ := ![1, 3, 3, 2, 2, 1]

example : word 2 = 3 ∧ stirlingDisplacement word 2 = 1 := by
  exact extremely_lucky_unlucky_car 3 word (by decide) (by decide)
    1 (by decide) 2 (by decide) (by decide)

example : word 4 = 2 ∧ stirlingDisplacement word 4 = 3 := by
  exact extremely_lucky_unlucky_car 3 word (by decide) (by decide)
    2 (by decide) 4 (by decide) (by decide)

example : word 5 = 1 ∧ stirlingDisplacement word 5 = 5 := by
  exact extremely_lucky_unlucky_car 3 word (by decide) (by decide)
    3 (by decide) 5 (by decide) (by decide)

end MathlibExtTest.Combinatorics.Enumerative.StirlingLuckyDisplacementExtremelyLuckyUnluckyCar
