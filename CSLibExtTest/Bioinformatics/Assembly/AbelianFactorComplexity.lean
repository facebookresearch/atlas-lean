/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.AbelianFactorComplexity
public meta import CSLibExt.Bioinformatics.Assembly.AbelianFactorComplexity

/-! # Abelian factor complexity fixtures

These examples distinguish letter multisets from ordered words, check the valid window
boundaries, and instantiate both bounds over a four-letter alphabet.
-/

namespace Cslib.Bioinformatics.Assembly

-- The two factors `[0, 1]` and `[1, 0]` count as one.
#guard abelianFactorComplexity ([0, 1, 0] : List (Fin 4)) 2 = 1
#guard abelianFactorComplexity ([0, 1, 0] : List (Fin 4)) 3 = 1
#guard abelianFactorComplexity ([0, 1, 0] : List (Fin 4)) 4 = 0
#guard abelianFactorComplexity ([] : List (Fin 4)) 0 = 1

-- With A = 0, C = 1, G = 2, T = 3, this is the source's nonmonotone count example.
private def sample : List (Fin 4) := [0, 0, 2, 1, 0, 2, 3, 1, 2, 2]

#guard abelianFactorComplexity sample 2 = 7
#guard abelianFactorComplexity sample 3 = 5

example : abelianFactorComplexity ([0, 1, 0] : List (Fin 2)) 2 ≤ 3 :=
  abelianFactorComplexity_le_alphabet [0, 1, 0] 2

example : 1 ≤ abelianFactorComplexity sample 2 ∧ abelianFactorComplexity sample 2 ≤ 10 :=
  (abelianFactorComplexity_four_letter_bounds sample).1 2 (by decide) (by decide)

-- Full complexity at length one attains the necessary word length exactly.
example : (1 + 3).choose 3 + 1 - 1 ≤ ([0, 1, 2, 3] : List (Fin 4)).length :=
  (abelianFactorComplexity_four_letter_bounds [0, 1, 2, 3]).2 1 (by decide)

-- The empty word attains full complexity at length zero and satisfies the bound.
example : (0 + 3).choose 3 + 0 - 1 ≤ ([] : List (Fin 4)).length :=
  (abelianFactorComplexity_four_letter_bounds []).2 0 (by decide)

-- At length two, there are already too few starting positions for full complexity.
example (w : List (Fin 4)) (h : w.length = 10) : abelianFactorComplexity w 2 ≠ 10 := by
  intro hfull
  have hlen := (abelianFactorComplexity_four_letter_bounds w).2 2 hfull
  rw [h] at hlen
  exact (by decide : ¬ (2 + 3).choose 3 + 2 - 1 ≤ 10) hlen

end Cslib.Bioinformatics.Assembly
