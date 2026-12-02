/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Destutter
public import MathlibExt.Combinatorics.ReducedComplexities

/-!
# Computing reductions of binary factors

A fixed-length factor of an infinite binary word can be reduced by mapping the word over
an interval of indices and then using Mathlib's `List.destutter` with disequality.

## References

* John M. Campbell, James D. Currie, and Narad Rampersad,
  [Reduced Complexities for Sequences Over Finite Alphabets](https://math.colgate.edu/~integers/aa34/aa34.pdf),
  INTEGERS 26 (2026), Article A34, pp. 1–15, Section 1 (reduction of a word).
-/

namespace MathlibExt.Combinatorics.ReducedComplexitiesWanted

/-- **Reduction of a factor by destuttering.** The reduction of the length-$n$ factor at
position $i$ in a binary word $x$ is the list of values of $x$ at the $n$ consecutive indices
starting at $i$, with consecutive equal letters collapsed by `List.destutter`. -/
public theorem redWord_factorList_eq_destutter (x : ℕ → Bool) (n i : ℕ) :
    redWord (InfiniteWord.factorList x n i) = ((List.range' i n).map x).destutter (· ≠ ·) := by
  have reduce (w : List Bool) : redWord w = w.destutter (· ≠ ·) := by
    induction w using List.twoStepInduction with
    | nil => simp [redWord]
    | singleton a => simp [redWord]
    | cons_cons a b w _ ih =>
      rw [redWord, List.destutter_cons_cons, ← List.destutter_cons', ← List.destutter_cons', ih]
      by_cases h : a = b <;> simp [h]
  rw [reduce]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp [InfiniteWord.factorList]

end MathlibExt.Combinatorics.ReducedComplexitiesWanted
