/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.LapMatrixCompleteOn
import Mathlib.Tactic.NormNum

/-!
# Tests for the Laplacians of complete graphs on vertex subsets

On `Fin 3`, the complete graph on `{0, 1}` is a single edge with the third vertex isolated, and
its Laplacian is computed entry by entry. The product rules are checked on nested and on disjoint
sets.
-/

open Matrix SimpleGraph

namespace MathlibExtTest.Combinatorics.SimpleGraph.LapMatrixCompleteOn

/-- The Laplacian of the complete graph on `{0, 1}` inside `Fin 3`. -/
lemma lapMatrix_completeOn_pair :
    (completeOn ({0, 1} : Finset (Fin 3))).lapMatrix ℤ = !![1, -1, 0; -1, 1, 0; 0, 0, 0] := by
  decide

/-- The Laplacian of the complete graph on all of `Fin 3`. -/
lemma lapMatrix_completeOn_univ :
    (completeOn (Finset.univ : Finset (Fin 3))).lapMatrix ℤ =
      !![2, -1, -1; -1, 2, -1; -1, -1, 2] := by
  decide

/-- Nested sets `{0, 1} ⊆ Fin 3`: the product is `3` times the smaller Laplacian. -/
example :
    (completeOn ({0, 1} : Finset (Fin 3))).lapMatrix ℤ *
        (completeOn (Finset.univ : Finset (Fin 3))).lapMatrix ℤ =
      (3 : ℤ) • (completeOn ({0, 1} : Finset (Fin 3))).lapMatrix ℤ := by
  simpa using (lapMatrix_completeOn_mul_of_subset (R := ℤ)
    (Finset.subset_univ ({0, 1} : Finset (Fin 3)))).1

/-- The same product computed from the entries. -/
example :
    (!![1, -1, 0; -1, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℤ) *
        !![2, -1, -1; -1, 2, -1; -1, -1, 2] = (3 : ℤ) • !![1, -1, 0; -1, 1, 0; 0, 0, 0] := by
  decide

/-- Disjoint sets `{0, 1}` and `{2}`: the product vanishes. -/
example :
    (completeOn ({0, 1} : Finset (Fin 3))).lapMatrix ℤ *
        (completeOn ({2} : Finset (Fin 3))).lapMatrix ℤ = 0 :=
  lapMatrix_completeOn_mul_of_disjoint (by decide)

/-- Two matrices with zero row sums and the same off-diagonal entries agree. -/
example : (completeOn (Finset.univ : Finset (Fin 3))).lapMatrix ℤ =
    !![2, -1, -1; -1, 2, -1; -1, -1, 2] := by
  refine Matrix.eq_of_offDiag_of_mulVec_one (lapMatrix_mulVec_one_eq_zero ℤ _) (by decide) ?_
  intro x y hxy
  rw [lapMatrix_completeOn_univ]

end MathlibExtTest.Combinatorics.SimpleGraph.LapMatrixCompleteOn
