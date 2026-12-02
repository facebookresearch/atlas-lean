/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AbelianSubgroupPrimeIndexNormalKourovka2Problem29
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.Tactic.NormNum

open MathlibExt.GroupTheory.AbelianSubgroupPrimeIndexNormalKourovka2Problem29Wanted
open scoped BigOperators

-- The quotient group in the witness has order 60, less than even the smallest lamp group.
example : Nat.card (alternatingGroup (Fin 5)) < Nat.card (Fin 6 → ZMod 2) := by
  rw [nat_card_alternatingGroup, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_zmod]
  decide

-- In particular a quotient of order two cannot be obtained from the perfect factor.
example (f : alternatingGroup (Fin 5) →* Multiplicative (ZMod 2)) :
    ¬ Function.Surjective f := by
  intro hf
  let : Group.IsPerfect (alternatingGroup (Fin 5)) :=
    ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  let : Group.IsPerfect (Multiplicative (ZMod 2)) := Group.IsPerfect.ofSurjective hf
  have h : Subsingleton (Multiplicative (ZMod 2)) :=
    Group.IsPerfect.subsingleton_of_isMulCommutative
  have heq := h.elim (Multiplicative.ofAdd (0 : ZMod 2)) (Multiplicative.ofAdd 1)
  exact (by decide : (0 : ZMod 2) ≠ 1) (congrArg Multiplicative.toAdd heq)

-- On a two-element translation orbit, a zero-one lamp has sum one; a constant one lamp has
-- sum zero. These values are computed without the augmentation map or the refutation theorem.
example :
    (∑ x : ZMod 2, if x = 1 then (1 : ZMod 2) else 0) = 1 ∧
    (∑ _ : ZMod 2, (1 : ZMod 2)) = 0 := by
  constructor
  · simp
  · simpa only [Finset.sum_const, Finset.card_univ, ZMod.card] using
      (show 2 • (1 : ZMod 2) = 0 by decide)

example :
    wreathAugmentation (AddMonoidHom.id (ZMod 2))
      (⟨fun x => if x = Multiplicative.ofAdd (1 : ZMod 2) then Multiplicative.ofAdd (1 : ZMod 2)
        else 1, Multiplicative.ofAdd (1 : ZMod 2)⟩ :
        Multiplicative (ZMod 2) ≀ᵣ Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 := by
  rw [wreathAugmentation_single, AddMonoidHom.id_apply]

example : ¬ abelianInProperNormalIffPrimeIndex := abelianInProperNormalIffPrimeIndex_refuted
