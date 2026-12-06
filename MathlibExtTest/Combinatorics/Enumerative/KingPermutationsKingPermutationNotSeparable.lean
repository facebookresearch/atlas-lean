/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KingPermutationsKingPermutationNotSeparable

/-!
# Tests for the nonseparable patterns in king permutations

Apply the theorem to `2413` and `3142`, using avoidance of the opposite pattern
to obtain each branch of its conclusion, and to the length-five king permutation `25314`.

## References

* Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
  INTEGERS 26 (2026), Article A59, Theorem 2.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.KingPermutationsKingPermutationNotSeparable

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

private def king2413 : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

private def king3142 : Equiv.Perm (Fin 4) := king2413.symm

private def king25314 : Equiv.Perm (Fin 5) :=
  ⟨![1, 4, 2, 0, 3], ![3, 0, 2, 4, 1], by decide, by decide⟩

example : HasPattern king2413 ![1, 3, 0, 2] := by
  have h := MetaMathlibExt.king_permutation_not_separable 4 (by decide) king2413 (by decide)
  refine h.resolve_right ?_
  rintro ⟨e, he, hπ⟩
  have h01 := he 0 1 (by decide)
  have h12 := he 1 2 (by decide)
  have h23 := he 2 3 (by decide)
  have e0 : e 0 = 0 := Fin.ext (by omega)
  have e1 : e 1 = 1 := Fin.ext (by omega)
  have hlt := (hπ 0 1).mp (by rw [e0, e1]; decide)
  exact (by decide : ¬ (![2, 0, 3, 1] : Fin 4 → Fin 4) 0 < ![2, 0, 3, 1] 1) hlt

example : HasPattern king3142 ![2, 0, 3, 1] := by
  have h := MetaMathlibExt.king_permutation_not_separable 4 (by decide) king3142 (by decide)
  refine h.resolve_left ?_
  rintro ⟨e, he, hπ⟩
  have h01 := he 0 1 (by decide)
  have h12 := he 1 2 (by decide)
  have h23 := he 2 3 (by decide)
  have e0 : e 0 = 0 := Fin.ext (by omega)
  have e1 : e 1 = 1 := Fin.ext (by omega)
  have hlt := (hπ 0 1).mpr (by decide)
  rw [e0, e1] at hlt
  exact (by decide : ¬ king3142 0 < king3142 1) hlt

example : HasPattern king25314 ![1, 3, 0, 2] ∨ HasPattern king25314 ![2, 0, 3, 1] := by
  exact MetaMathlibExt.king_permutation_not_separable 5 (by decide) king25314 (by decide)

end MathlibExtTest.Combinatorics.Enumerative.KingPermutationsKingPermutationNotSeparable
