/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Algebraic.Coherence.CrossingWordReduction
public import MathlibExt.CategoryTheory.Tricategory.Algebraic.Coherence.CrossingPaths
public import MathlibExt.CategoryTheory.Tricategory.Algebraic.Coherence.CrossingCriticalPairs
public import MathlibExt.CategoryTheory.Tricategory.Algebraic.Coherence.CrossingPathCoherence

/-!
# Concrete clients for crossing normalization and path coherence

These clients retain actual occurrence words and contexts, including repeated
labels for inversion counting and distinct labels for elementary crossings.
-/

@[expose] public section

namespace CategoryTheory.Gurski.Tests.CrossingCoherence

open CrossingWordReduction CrossingCriticalPairs

example : smaller 3 [] = 0 := rfl
example : smaller 3 [4, 2, 3, 1] = 2 := by decide

example : inversions [] = 0 := rfl
example : inversions [1, 1, 1] = 0 := by decide
example : inversions [3, 2, 1] = 3 := by decide
example : inversions [4, 3, 2, 1] = 6 := by decide
example : inversions [2, 1, 2, 1] = 3 := by decide

example : Reduction [9, 3, 1, 8] [9, 1, 3, 8] :=
  Reduction.swap [9] [8] 3 1 (by decide)

example : Reduction [9, 3, 1, 8] [9, 1, 3, 8] :=
  ((Reduction.swap [] [] 3 1 (by decide)).prefix [9]).suffix [8]

example : inversions [9, 3, 1, 8] = inversions [9, 1, 3, 8] + 1 :=
  inversions_context_swap 3 1 [9] [8] (by decide)

example : inversions [9, 1, 3, 8] < inversions [9, 3, 1, 8] :=
  (Reduction.swap [9] [8] 3 1 (by decide)).inversions_lt

example : normalForm [2, 1, 2, 1] = [1, 1, 2, 2] := by
  apply List.Perm.eq_of_sortedLE (normalForm_sorted [2, 1, 2, 1]).sortedLE
    (show ([1, 1, 2, 2] : List Nat).Pairwise (· ≤ ·) from by decide).sortedLE
  exact (normalForm_perm [2, 1, 2, 1]).symm.trans (by decide)

example : Relation.ReflTransGen Reduction [3, 2, 1] [1, 2, 3] :=
  braid_left_path [] [] 3 2 1 (by decide) (by decide)

example : Relation.ReflTransGen Reduction [3, 2, 1] [1, 2, 3] :=
  braid_right_path [] [] 3 2 1 (by decide) (by decide)

example : ∃ z, Relation.ReflTransGen Reduction [2, 3, 1] z ∧
    Relation.ReflTransGen Reduction [3, 1, 2] z :=
  local_join (headSwap 3 2 [1] (by decide))
    (.tail 3 (headSwap 2 1 [] (by decide)))
    (headSwap_decreases 3 2 [1] (by decide))
    (.tail 3 (headSwap_decreases 2 1 [] (by decide)))

private def braidA : CrossingPaths.Path [9, 3, 2, 1, 8] [9, 1, 2, 3, 8] :=
  CrossingPaths.braidLeft [9] [8] 3 2 1 (by decide) (by decide) (by decide)

private def braidB : CrossingPaths.Path [9, 3, 2, 1, 8] [9, 1, 2, 3, 8] :=
  CrossingPaths.braidRight [9] [8] 3 2 1 (by decide) (by decide) (by decide)

example : CrossingPaths.Rel braidA braidB :=
  CrossingPaths.Rel.braid [9] [8] 3 2 1 (by decide) (by decide) (by decide)

example : CrossingPathCoherence.ContextRel braidA braidB :=
  CrossingPathCoherence.paths_coherent braidA braidB

example : CrossingPathCoherence.ContextRel (braidA.comp braidA.reverse) (.nil [9, 3, 2, 1, 8]) :=
  .base braidA.comp_reverse

example : CrossingPathCoherence.ContextRel
    (braidA.comp (braidA.reverse.comp braidB)) braidB :=
  CrossingPathCoherence.paths_coherent _ _

private def distantA : CrossingPaths.Path [9, 4, 3, 7, 2, 1, 8] [9, 3, 4, 7, 1, 2, 8] :=
  CrossingPaths.distantLeft [9] [7] [8] 4 3 2 1 (by decide) (by decide)

private def distantB : CrossingPaths.Path [9, 4, 3, 7, 2, 1, 8] [9, 3, 4, 7, 1, 2, 8] :=
  CrossingPaths.distantRight [9] [7] [8] 4 3 2 1 (by decide) (by decide)

example : CrossingPaths.Rel distantA distantB :=
  CrossingPaths.Rel.distant [9] [7] [8] 4 3 2 1 (by decide) (by decide)

example : CrossingPathCoherence.ContextRel distantA distantB :=
  CrossingPathCoherence.paths_coherent distantA distantB

end CategoryTheory.Gurski.Tests.CrossingCoherence
