/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.ExtendedTreeMetricHardness
import Mathlib.Data.Fintype.Fin

/-! # Pair-counting conventions on the weighted-star reduction -/

namespace Phylogenetics.WeightedStar

private def sourceStar (i : Fin 12) : ℕ := i.val / 2
private def targetStar (i : Fin 12) : ℕ := i.val / 6
private def forwardPairs := (Finset.univ : Finset (Fin 12)).offDiag.filter fun p => p.1 < p.2

-- Six source stars of size two fit into two target stars of size six without splitting a star.
-- Every unordered pair contributes one at the identity assignment.
set_option maxRecDepth 8192 in
example : pairCost sourceStar targetStar (Equiv.refl _) forwardPairs 1 = 66 ∧
    pairCost sourceStar targetStar (Equiv.refl _) forwardPairs 2 = 66 := by decide

-- Including both orientations doubles both costs, with no diagonal contribution.
set_option maxRecDepth 8192 in
example : pairCost sourceStar targetStar (Equiv.refl _) Finset.univ.offDiag 1 = 132 ∧
    pairCost sourceStar targetStar (Equiv.refl _) Finset.univ.offDiag 2 = 132 := by decide

-- Even after minimizing over all assignments, the unordered threshold is unattainable for
-- either ordered objective. This lower bound works for every exponent.
example (e : Equiv.Perm (Fin 12)) (q : ℕ) :
    132 ≤ pairCost sourceStar targetStar e Finset.univ.offDiag q := by
  rw [pairCost_eq _ _ _ _ (fun _ hp => (Finset.mem_offDiag.mp hp).2.2)]
  simpa [Finset.offDiag_card] using Nat.le_add_right 132 _

-- The pair (0,1) has length 20 in the source and 23 if the assignment splits it.
example : Nat.dist (pathLength 20 sourceStar 0 1) (pathLength 21 targetStar 0 6) = 3 := by decide

end Phylogenetics.WeightedStar
