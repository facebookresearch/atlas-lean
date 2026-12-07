/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import MathlibExt.Combinatorics.LatinSquare.TransversalParity

/-!
# Tests for the parity of Latin square transversals

An intercalate trade in the cyclic square of order six gives a positive count.
The cyclic square of order three shows the conclusion can fail at another order.
-/

namespace LatinTransversalParityTest

/-- The cyclic square of order six after swapping the two symbols in the intercalate
on rows 0 and 3 and columns 0 and 3. -/
private def tradedSix : Fin 6 → Fin 6 → Fin 6 :=
  ![![3, 1, 2, 0, 4, 5],
    ![1, 2, 3, 4, 5, 0],
    ![2, 3, 4, 5, 0, 1],
    ![0, 4, 5, 3, 1, 2],
    ![4, 5, 0, 1, 2, 3],
    ![5, 0, 1, 2, 3, 4]]

private theorem tradedSix_transversal_count :
    Nat.card {p : Equiv.Perm (Fin 6) // Function.Bijective (fun r => tradedSix r (p r))} =
      32 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem four_dvd_tradedSix_transversal_count :
    4 ∣ Nat.card {p : Equiv.Perm (Fin 6) // Function.Bijective (fun r => tradedSix r (p r))} :=
  Equiv.Perm.four_dvd_card_latin_transversals tradedSix (by decide) (by decide) (by decide)

/-- The cyclic Latin square of order three. -/
private def cyclicThree (i j : Fin 3) : Fin 3 := i + j

private theorem cyclicThree_rows : ∀ r, Function.Bijective (cyclicThree r) := by decide

private theorem cyclicThree_cols :
    ∀ c, Function.Bijective (fun r => cyclicThree r c) := by decide

private theorem cyclicThree_transversal_count :
    Nat.card {p : Equiv.Perm (Fin 3) // Function.Bijective (fun r => cyclicThree r (p r))} =
      3 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem not_four_dvd_cyclicThree_transversal_count :
    ¬ 4 ∣ Nat.card {p : Equiv.Perm (Fin 3) // Function.Bijective (fun r => cyclicThree r (p r))} := by
  rw [cyclicThree_transversal_count]
  decide

end LatinTransversalParityTest
