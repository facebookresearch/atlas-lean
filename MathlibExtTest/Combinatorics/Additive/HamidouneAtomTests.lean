/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.HamidouneAtom
import Mathlib.Data.ZMod.Basic

open scoped Pointwise

-- The test client only defines private fixtures.
set_option linter.privateModule false

private def generators : Finset (ZMod 6) := {0, 1}

private theorem generators_closure : AddSubgroup.closure (generators : Set (ZMod 6)) = ⊤ := by
  have hone : (1 : ZMod 6) ∈ AddSubgroup.closure (generators : Set (ZMod 6)) :=
    AddSubgroup.subset_closure (by decide)
  apply top_unique
  intro x _
  have hx := (AddSubgroup.closure (generators : Set (ZMod 6))).nsmul_mem hone x.val
  simpa [nsmul_eq_mul] using hx

example :
    generators.card ≤ 2 * (({0, 1, 2} + generators).card - ({0, 1, 2} : Finset (ZMod 6)).card) :=
  Finset.card_le_two_mul_card_add_sub_card (by decide) generators_closure
    ⟨0, by decide⟩ (by decide)

-- The one-step bound is attained for this nonempty A with a proper sumset.
example :
    generators.card = 2 * (({0, 1, 2} + generators).card - ({0, 1, 2} : Finset (ZMod 6)).card) := by
  decide

example : 0 • generators = {0} := by decide

example : (0 : ℕ) * generators.card ≤ 2 * ((0 : ℕ) • generators).card :=
  Finset.mul_card_le_two_mul_card_nsmul (by decide) generators_closure (by decide)

example : (2 : ℕ) • generators = {0, 1, 2} := by decide

example : 2 * generators.card ≤ 2 * ((2 : ℕ) • generators).card :=
  Finset.mul_card_le_two_mul_card_nsmul (by decide) generators_closure (by decide)

example : (7 : ℕ) • generators = Finset.univ :=
  Finset.nsmul_eq_univ_of_two_mul_card_lt (by decide) generators_closure (by decide)

-- Removing the generation hypothesis permits zero growth in the proper even subgroup.
example :
    let A : Finset (ZMod 6) := {0, 2, 4}
    0 ∈ A ∧ A.Nonempty ∧ A + A ≠ Finset.univ ∧
      ¬ A.card ≤ 2 * ((A + A).card - A.card) := by
  decide

-- The generating set also fails the one-step bound with an empty input set.
example :
    (∅ + generators) ≠ Finset.univ ∧
      ¬ generators.card ≤ 2 * ((∅ + generators).card - (∅ : Finset (ZMod 6)).card) := by
  decide
