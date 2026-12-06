/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Search.ChanHeRecursionNode
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic

/-!
# Tests for one node of the Chan-He recursion

The expected light elements, solutions and arrays are worked out by hand from the residues. The
instances test both directions of the equivalence, the wrap of an index sum past `M`, and the
passage of a solution with a heavy element to a child node. The last tests show that each
hypothesis of `chanHe_recursion_node` is needed.
-/

namespace Cslib.Algorithms.Lean.ThreeSum

/-! ### Light elements and solutions -/

-- Modulo 2 the even elements 0, 2, 4 collide; 1 is the only light element.
example : lightElements {0, 1, 2, 4} 2 = {1} := by
  decide

-- Negative elements: -3, 2 and 7 are congruent to 2 modulo 5, and 4 is alone.
example : lightElements {-3, 2, 4, 7} 5 = {4} := by
  decide

-- Modulo 1 every element of a set with two or more elements is heavy.
example : lightElements {0, 1, 2} 1 = ∅ := by
  decide

-- Modulo 0 congruence is equality, so every element is light.
example : lightElements {0, 1, 2} 0 = {0, 1, 2} := by
  decide

-- The only solution of `({1, 2}, {-3, 5}, {0, 1})` is `(2, -3, 1)`.
example : threeSumSolutions {1, 2} {-3, 5} {0, 1} = {(2, -3, 1)} := by
  decide

-- Solutions are ordered triples, one element from each set in turn: `(0, 1, -1)` solves
-- `({0}, {1}, {-1})`, and `({1}, {0}, {-1})` has the solution `(1, 0, -1)` instead.
example : threeSumSolutions {0} {1} {-1} = {(0, 1, -1)} ∧
    threeSumSolutions {1} {0} {-1} = {(1, 0, -1)} := by
  decide

/-! ### The arrays -/

-- Modulo 3 the light elements 1 and 5 of `{1, 5}` sit at the indices 1 and 2; the other four of
-- the six entries are `K = 19`.
example : chanHeSummandArray {1, 5} 3 19 = ![19, 1, 5, 19, 19, 19] := by
  decide

-- Heavy elements are left out: 0 and 3 collide modulo 3, so only 4 is placed, at the index 1.
example : chanHeSummandArray {0, 3, 4} 3 16 = ![16, 4, 16, 16, 16, 16] := by
  decide

-- The target array holds `-r` at the indices `(-r) mod M` and `(-r) mod M + M`: for `R = {-3, 4}`
-- and `M = 3`, the value `3` sits at 0 and 3, `-4` at 2 and 5, and `4K = 76` at 1 and 4.
example : chanHeTargetArray {-3, 4} 3 19 = ![3, 76, -4, 3, 76, -4] := by
  decide

-- For `M = 0` both arrays are empty.
example : chanHeSummandArray {0} 0 1 = ![] ∧ chanHeTargetArray {0} 0 1 = ![] := by
  decide

/-! ### The node -/

-- `({1, 5}, {2, 6}, {-3, 4})` modulo 3 has no heavy element and the one solution `(1, 2, -3)`.
-- It is found at the indices `i = 1` and `j = 2`, whose sum `3 = 0 + M` wraps past `M`:
-- `X[1] + Y[2] = 1 + 2 = 3 = Z[3]`.
example : ConvolutionThreeSum (chanHeSummandArray {1, 5} 3 19) (chanHeSummandArray {2, 6} 3 19)
    (chanHeTargetArray {-3, 4} 3 19) :=
  (chanHe_recursion_node {1, 5} {2, 6} {-3, 4} (M := 3) (by decide) (K := 19) (by decide)
    (by decide)).1.1 ⟨1, 2, -3, by decide, by decide, by decide, by decide⟩

-- The converse, read off the instance: `({2, 4}, {3, 5}, {-7, -6})` modulo 4 has the two light
-- solutions `(2, 5, -7)` and `(4, 3, -7)`, at the index pairs `(2, 1)` and `(0, 3)`.
example : ∃ p q r, (p, q, r) ∈ threeSumSolutions {2, 4} {3, 5} {-7, -6} ∧
    p ∈ lightElements {2, 4} 4 ∧ q ∈ lightElements {3, 5} 4 ∧ r ∈ lightElements {-7, -6} 4 :=
  (chanHe_recursion_node {2, 4} {3, 5} {-7, -6} (M := 4) (by decide) (K := 22) (by decide)
    (by decide)).1.2 (by rw [convolutionThreeSum_iff_any]; decide)

-- Modulo 3, `0 ≡ 3` in `P = {0, 3, 4}` and `-5 ≡ 1` in `R = {-5, -1, 1}` are heavy, and each of
-- the solutions `(0, 1, -1)`, `(3, 2, -5)` and `(4, 1, -5)` uses one of them: the instance has no
-- solution.
example : ¬ ConvolutionThreeSum (chanHeSummandArray {0, 3, 4} 3 16)
    (chanHeSummandArray {1, 2} 3 16) (chanHeTargetArray {-5, -1, 1} 3 16) := by
  rw [convolutionThreeSum_iff_any]
  decide

-- The solution `(0, 1, -1)` uses the heavy element 0 of `P`, so it is a solution of the child
-- node in which `P` is replaced by its heavy elements `{0, 3}`.
example : (0, 1, -1) ∈ threeSumSolutions (heavyElements {0, 3, 4} 3) {1, 2} {-5, -1, 1} :=
  (chanHe_recursion_node {0, 3, 4} {1, 2} {-5, -1, 1} (M := 3) (by decide) (K := 16) (by decide)
    (by decide)).2.1 0 1 (-1) (by decide) (by decide)

-- Likewise `(4, 1, -5)` uses the heavy element `-5` of `R`.
example : (4, 1, -5) ∈ threeSumSolutions {0, 3, 4} {1, 2} (heavyElements {-5, -1, 1} 3) :=
  (chanHe_recursion_node {0, 3, 4} {1, 2} {-5, -1, 1} (M := 3) (by decide) (K := 16) (by decide)
    (by decide)).2.2.2 4 1 (-5) (by decide) (by decide)

/-! ### Each hypothesis is needed -/

-- `1 ≤ M`: modulo 0 every element is light, and `(0, 0, 0)` is a light solution of
-- `({0}, {0}, {0})`, but the arrays are empty and have no solution.
example : (0, 0, 0) ∈ threeSumSolutions {0} {0} {0} ∧ (0 : ℤ) ∈ lightElements {0} 0 ∧
    ¬ ConvolutionThreeSum (chanHeSummandArray {0} 0 1) (chanHeSummandArray {0} 0 1)
      (chanHeTargetArray {0} 0 1) := by
  refine ⟨by decide, by decide, ?_⟩
  rw [convolutionThreeSum_iff_any]
  decide

-- `1 ≤ K`: for three empty sets and `K = 0` every entry is `0`, so `X[0] + Y[0] = Z[0]`, but
-- there is no solution.
example : threeSumSolutions ∅ ∅ ∅ = ∅ ∧
    ConvolutionThreeSum (chanHeSummandArray ∅ 1 0) (chanHeSummandArray ∅ 1 0)
      (chanHeTargetArray ∅ 1 0) := by
  refine ⟨by decide, ?_⟩
  rw [convolutionThreeSum_iff_any]
  decide

-- `3 |a| < K`: for `P = Q = ∅`, `R = {-2}`, `M = 1` and `K = 1`, `X[0] + Y[0] = 1 + 1 = 2 = Z[0]`,
-- but there is no solution.
example : threeSumSolutions ∅ ∅ {-2} = ∅ ∧
    ConvolutionThreeSum (chanHeSummandArray ∅ 1 1) (chanHeSummandArray ∅ 1 1)
      (chanHeTargetArray {-2} 1 1) := by
  refine ⟨by decide, ?_⟩
  rw [convolutionThreeSum_iff_any]
  decide

end Cslib.Algorithms.Lean.ThreeSum
