/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.MonotoneEFX
import Mathlib.Tactic

/-!
# Tests for EFX allocations with monotone valuations

* The source's example of Section 4.1: two goods `0` and `1` and the monotone, non-additive
  valuation with `v {0} = 0`, `v {1} = 1` and `v {0, 1} = 2`. Giving both goods to agent `0` is not
  EFX, while giving each agent one good is; moving good `0` to agent `1` improves the first
  allocation in the order of the proof.
* The theorem gives an EFX allocation for two agents sharing that valuation, and for two agents
  with that valuation and the valuation counting goods.
-/

open Finset MathlibExt.GameTheory.FairDivision.Indivisible
  MathlibExt.GameTheory.FairDivision.MonotoneEFX

namespace MathlibExtTest.GameTheory.FairDivision.MonotoneEFX

-- The number of goods of a bundle if it contains good `1`, and `0` otherwise.
private def f (S : Finset (Fin 2)) : ℕ := if (1 : Fin 2) ∈ S then S.card else 0

private noncomputable def v (S : Finset (Fin 2)) : ℝ := f S

private theorem f_mono : Monotone f := by
  intro S T hST
  unfold f
  split_ifs with h1 h2
  · exact card_le_card hST
  · exact absurd (hST h1) h2
  · exact Nat.zero_le _
  · exact le_rfl

private theorem v_mono : Monotone v := fun _ _ h => by
  unfold v
  exact_mod_cast f_mono h

-- Agent `0` gets both goods.
private def both : Fin 2 → Fin 2 := fun _ => 0

-- Agent `0` gets good `1` and agent `1` gets good `0`.
private def split : Fin 2 → Fin 2 := fun g => if g = 1 then 0 else 1

example : ¬ ∀ i j, ∀ g ∈ bundle both j, v ((bundle both j).erase g) ≤ v (bundle both i) := by
  intro h
  have h10 := h 1 0 0 (by decide)
  simp only [v, Nat.cast_le] at h10
  exact absurd h10 (by decide)

example : ∀ i j, ∀ g ∈ bundle split j, v ((bundle split j).erase g) ≤ v (bundle split i) := by
  simp only [v, Nat.cast_le]
  decide

example : Improves v both (Function.update both 0 1) :=
  improves_update v_mono (i := 1) (j := 0) (g := 0) (by decide)
    (by simp only [v, Nat.cast_lt]; decide)

example : ∃ A : Fin 2 → Fin 2, ∀ i j, ∀ g ∈ bundle A j, v ((bundle A j).erase g) ≤ v (bundle A i) :=
  exists_efx_of_monotone.2 (Fin 2) v v_mono

-- The valuation counting goods.
private noncomputable def count (S : Finset (Fin 2)) : ℝ := S.card

example : ∃ A : Fin 2 → Fin 2, ∀ i j, ∀ g ∈ bundle A j,
    (![v, count] i) ((bundle A j).erase g) ≤ (![v, count] i) (bundle A i) := by
  refine (exists_efx_of_monotone.{0}).1 ![v, count] fun i => ?_
  fin_cases i
  · exact v_mono
  · intro S T h
    change (S.card : ℝ) ≤ T.card
    exact_mod_cast card_le_card h

end MathlibExtTest.GameTheory.FairDivision.MonotoneEFX
