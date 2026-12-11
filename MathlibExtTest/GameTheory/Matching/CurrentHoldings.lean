/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.CurrentHoldings
import Mathlib.Data.Fintype.EquivFin

namespace MathlibExtTest.GameTheory.Matching.CurrentHoldings

open MathlibExt.GameTheory.Matching

-- Everyone prefers the next house to their own, and prefers their own to the third. No
-- two-agent swap improves both participants, but the directed three-cycle improves all three.
private def cyclicRank (i h : Fin 3) : ℕ := if h = finRotate 3 i then 0 else if h = i then 1 else 2
private def cyclic : HousingMarket (Fin 3) (Fin 3) where
  endowment := Equiv.refl _
  pref i := StableMechanism.rankOrder (cyclicRank i) (by revert i; decide)

example : (∀ i j : Fin 3, i ≠ j → ¬ (cyclic.pref i).lt j i ∨ ¬ (cyclic.pref j).lt i j) ∧
    cyclic.ImprovesAllocation cyclic.endowment (finRotate 3) ∧
    (∃ f : Equiv.Perm (Fin 3), f.IsCycle ∧ ∀ j, f j ≠ j → (cyclic.pref j).lt (f j) j) := by
  have gain : ∀ i : Fin 3, (cyclic.pref i).lt (finRotate 3 i) i := by
    change ∀ i : Fin 3, cyclicRank i (finRotate 3 i) < cyclicRank i i; decide
  have improves : cyclic.ImprovesAllocation cyclic.endowment (finRotate 3) :=
    ⟨fun i => .inr (gain i), 0, gain 0⟩
  refine ⟨?_, improves, (cyclic.improvement_iff_single_cycle _).mp ⟨_, improves⟩⟩
  change ∀ i j : Fin 3, i ≠ j →
    ¬ cyclicRank i j < cyclicRank i i ∨ ¬ cyclicRank j i < cyclicRank j j
  decide

-- A current-house block may include an unchanged agent. The productive two-agent trade can
-- also be confined to its own coalition, as the fixed-outside equivalence requires.
private def exchange : HousingMarket (Fin 3) (Fin 3) where
  endowment := Equiv.refl _
  pref i := StableMechanism.rankOrder (fun h => (Equiv.swap ((Equiv.swap 0 1) i) 0 h).val)
    (Fin.val_injective.comp (Equiv.swap _ _).injective)

example : (exchange.atAllocation exchange.endowment).WeaklyBlocks exchange.endowment {0, 1} ∧
    (exchange.atAllocation exchange.endowment).WeaklyBlocks exchange.endowment Finset.univ := by
  let f := Equiv.swap (0 : Fin 3) 1
  have imp : exchange.ImprovesAllocation exchange.endowment f := by
    change (∀ i : Fin 3, f i = i ∨ (Equiv.swap (f i) 0 (f i)).val < (Equiv.swap (f i) 0 i).val) ∧
      ∃ i : Fin 3, (Equiv.swap (f i) 0 (f i)).val < (Equiv.swap (f i) 0 i).val
    decide
  constructor
  · apply (exchange.current_block_iff_fixed_outside _ _).mpr
    exact ⟨f, imp, by decide⟩
  · apply (exchange.current_block_iff_fixed_outside _ _).mpr
    exact ⟨f, imp, by simp⟩

-- A singleton cannot change its current house, unlike an original owner reclaiming a house.
example {A H : Type*} [Finite A] [Nonempty A] (M : HousingMarket A H) (x : A ≃ H) (i : A) :
    ¬ (M.atAllocation x).StrictlyBlocks x {i} := by
  rw [(M.atAllocation x).strictlyBlocks_singleton_iff]; exact (M.pref i).irrefl _

end MathlibExtTest.GameTheory.Matching.CurrentHoldings
