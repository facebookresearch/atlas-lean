/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Indexing.MaximalRepeats
meta import CSLibExt.Bioinformatics.Indexing.MaximalRepeats

/-!
# Examples and boundary checks for maximal repeats and minimal absent words

The string `ACTAACTG` of Example 1 of Pinho et al. is written over `ℕ` with `A = 0`, `C = 1`,
`G = 2` and `T = 3`. The checks cover the virtual characters at both ends of the string, the empty
word, and the necessity of a nonempty middle in Theorem 2.
-/

namespace Cslib.Bioinformatics.Indexing.MaximalRepeatsTest

open MaximalRepeats MinimalAbsentWords

-- Example 1 of Pinho et al.: `S = ACTAACTG`.
private abbrev ex : List ℕ := [0, 1, 3, 0, 0, 1, 3, 2]

-- `A` occurs at `0`, `3` and `4`, with left characters `#`, `T`, `A` and right characters `C`,
-- `A`, `C`; the occurrences at `0` and `3` form a maximal repeated pair.
private theorem pair_A : IsMaximalRepeatedPair ex 0 3 [0] := by decide

private theorem maximalRepeat_A : IsMaximalRepeat ex [0] := by decide

-- `ACT` occurs at `0` and `4`: left characters `#` and `A`, right characters `A` and `G`.
private theorem maximalRepeat_ACT : IsMaximalRepeat ex [0, 1, 3] := by decide

-- The empty word occurs at `0` (between `#` and `A`) and at `1` (between `A` and `C`).
private theorem maximalRepeat_nil : IsMaximalRepeat ex [] := by decide

-- `C`, `CT` and `T` repeat, but always after the same letter; `G` and `ACTG` occur once; `AT` is
-- absent.
private theorem not_maximalRepeat : ¬ IsMaximalRepeat ex [1] ∧ ¬ IsMaximalRepeat ex [1, 3] ∧
    ¬ IsMaximalRepeat ex [3] ∧ ¬ IsMaximalRepeat ex [2] ∧ ¬ IsMaximalRepeat ex [0, 1, 3, 2] ∧
    ¬ IsMaximalRepeat ex [0, 3] := by
  decide

-- The sets of Theorem 2 for `α = A`.
#guard leftChars ex [0] = {none, some 3, some 0}
#guard rightChars ex [0] = {some 1, some 0}
#guard enclosingPairs ex [0] = {(none, some 1), (some 3, some 0), (some 0, some 1)}

-- The sets of Theorem 2 for `α = ACT`; `G` ends the string, so `†` (`none`) never follows `ACT`.
#guard enclosingPairs ex [0, 1, 3] = {(none, some 0), (some 0, some 2)}

-- The suffix array, the LCP array and the Burrows–Wheeler transform of `ACTAACTG` with the sentinel
-- appended: Table 1 of Pinho et al. with a first row for the sentinel suffix. The adjacent rows of
-- `ACTAACTG` and `ACTG` have LCP entry `3`, the length of the maximal repeat `ACT`, and their
-- Burrows–Wheeler symbols `⊥` and `A` differ, as their left characters `#` and `A` do.
#guard Cslib.Algorithms.Lean.SuffixArray.suffixArray (BWT.withSentinel ex) =
  [8, 3, 0, 4, 1, 5, 7, 2, 6]
#guard Cslib.Algorithms.Lean.SuffixArray.lcpArray (BWT.withSentinel ex) = [0, 1, 3, 0, 2, 0, 0, 1]
#guard BWT.bwt ex = [((2 : ℕ) : WithBot ℕ), (3 : ℕ), ⊥, (0 : ℕ), (0 : ℕ), (0 : ℕ), (3 : ℕ),
  (1 : ℕ), (1 : ℕ)]

-- The minimal absent words of length at least three are `AAA`, `TAC` and `AACTA`, as in Example 1.
#guard (enumerate ex).filter (3 ≤ ·.length) = {[0, 0, 0], [3, 0, 1], [0, 0, 1, 3, 0]}

-- `TAC` and `AACTA` from Theorem 2: the letters lie in `L_α` and `R_α`, and the pair encloses no
-- occurrence.
private theorem minimalAbsent_TAC : IsMinimalAbsent ex [3, 0, 1] :=
  (isMinimalAbsent_iff_not_mem_enclosingPairs (α := [0]) (by decide) (by decide)).mpr (by decide)

private theorem minimalAbsent_AACTA : IsMinimalAbsent ex [0, 0, 1, 3, 0] :=
  (isMinimalAbsent_iff_not_mem_enclosingPairs (α := [0, 1, 3]) (by decide) (by decide)).mpr
    (by decide)

-- The pair `(T, A)` encloses the occurrence of `A` at `3`, so `TAA` occurs.
private theorem not_minimalAbsent_TAA : ¬ IsMinimalAbsent ex [3, 0, 0] :=
  fun h => (isMinimalAbsent_iff_not_mem_enclosingPairs (α := [0]) (by decide) (by decide)).mp h
    (by decide)

-- In `aaa`, the occurrences of `aa` at `0` and `1` differ through the virtual characters: `#`
-- against `a` on the left and `a` against `†` on the right. `aaa` itself occurs once.
private theorem maximalRepeat_aa : IsMaximalRepeat [0, 0, 0] [0, 0] := by decide

private theorem not_maximalRepeat_aaa : ¬ IsMaximalRepeat [0, 0, 0] [0, 0, 0] := by decide

-- The empty string has a single occurrence of the empty word, and no maximal repeat.
private theorem not_maximalRepeat_empty (α : List ℕ) : ¬ IsMaximalRepeat [] α := by
  rintro ⟨p₁, p₂, hne, h₁, h₂, -⟩
  have := h₁.1
  have := h₂.1
  simp_all

-- For `S = ab`, the empty middle with `l = b` and `r = a` meets the hypotheses of Theorem 2 and
-- encloses no occurrence, but `ba` has length two.
private theorem nil_middle : some 1 ∈ leftChars [0, 1] [] ∧ some 0 ∈ rightChars [0, 1] [] ∧
    (some 1, some 0) ∉ enclosingPairs [0, 1] [] ∧
      ¬ (3 ≤ [1, 0].length ∧ IsMinimalAbsent [0, 1] [1, 0]) :=
  nil_middle_counterexample (by decide)

-- Still, `ba` satisfies `IsMinimalAbsent`, whose length bound is two.
private theorem minimalAbsent_ba : IsMinimalAbsent [0, 1] [1, 0] :=
  (isMinimalAbsent_iff_not_mem_enclosingPairs (α := []) (by decide) (by decide)).mpr (by decide)

-- `A` labels a left-diverse internal node of the suffix tree of `ACTAACTG`; no such label holds
-- the terminator.
private theorem leftDiverse_A : IsLeftDiverseInternalLabel ex [some 0] :=
  isLeftDiverseInternalLabel_iff.mpr ⟨[0], maximalRepeat_A, rfl⟩

private theorem not_leftDiverse_terminator : ¬ IsLeftDiverseInternalLabel ex [some 0, none] := by
  intro h
  obtain ⟨α, -, hα⟩ := isLeftDiverseInternalLabel_iff.mp h
  have : none ∈ α.map some := by rw [← hα]; simp
  simp at this

end Cslib.Bioinformatics.Indexing.MaximalRepeatsTest
