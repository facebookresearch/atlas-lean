/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.FibonacciDiffsequenceRamseyLucasSetNotFourAccessible

/-!
# Tests for the Lucas $4$-accessibility obstruction

The Lucas numbers are not $5$-accessible, hence not accessible, and every Lucas $3$-term
diffsequence is split by some $4$-coloring, in particular the triple $1, 2, 3$.
-/

namespace MathlibExtTest.Combinatorics.Words.FibonacciDiffsequenceRamseyLucasSetNotFourAccessible

open MetaMathlibExt

-- The Lucas numbers are not $5$-accessible.
example : ¬ IsRAccessible 5 (Set.range lucasNumber) :=
  lucasSet_not_four_accessible.2 5 (by decide)

-- Hence the Lucas set is not accessible.
example : ¬ IsAccessible (Set.range lucasNumber) := by
  intro h
  exact lucasSet_not_four_accessible.2 4 (by decide) (h 4 (by decide))

-- Every Lucas $3$-term diffsequence is split by some $4$-coloring.
example (x : Fin 3 → ℕ+)
    (hdiff : IsDDiffSequence (Set.range lucasNumber) (fun i => ((x i : ℕ) : ℤ))) :
    ∃ c : ℕ+ → Fin 4, ∃ i j, c (x i) ≠ c (x j) := by
  obtain ⟨c, hc⟩ := lucasSet_not_four_accessible.1
  refine ⟨c, ?_⟩
  by_contra hcon
  exact hc ⟨x, fun i j => by_contra (fun hne => hcon ⟨i, j, hne⟩), hdiff⟩

-- The triple $1, 2, 3$ is a Lucas diffsequence, so some $4$-coloring splits it.
example : ∃ c : ℕ+ → Fin 4, ∃ i j : Fin 3,
    c (⟨i.val + 1, by omega⟩ : ℕ+) ≠ c (⟨j.val + 1, by omega⟩ : ℕ+) := by
  obtain ⟨c, hc⟩ := lucasSet_not_four_accessible.1
  refine ⟨c, ?_⟩
  by_contra hcon
  apply hc
  refine ⟨fun i => ⟨i.val + 1, by omega⟩,
    fun i j => by_contra (fun hne => hcon ⟨i, j, hne⟩), ?_⟩
  intro i hi
  refine ⟨1, ⟨1, rfl⟩, ?_⟩
  show ((((i + 1 + 1 : ℕ)) : ℤ)) - ((((i + 1 : ℕ))) : ℤ) = (((1 : ℕ)) : ℤ)
  omega

end MathlibExtTest.Combinatorics.Words.FibonacciDiffsequenceRamseyLucasSetNotFourAccessible
