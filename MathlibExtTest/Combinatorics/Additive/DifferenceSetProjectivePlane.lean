/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.DifferenceSetProjectivePlane
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-! # Tests for the cyclic projective plane of a perfect difference set -/

open Finset Pointwise MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Additive.DifferenceSetProjectivePlane

-- The perfect difference set `{0, 1, 3}` modulo `7 = 2 ^ 2 + 2 + 1` (the Fano plane).
abbrev fanoSet : Finset (ZMod (2 ^ 2 + 2 + 1)) := {0, 1, 3}

-- Every nonzero residue modulo `7` is a difference of `{0, 1, 3}` in exactly one way.
theorem fanoSet_perfect : ∀ x : ZMod (2 ^ 2 + 2 + 1), x ≠ 0 →
    ∃! ab : fanoSet × fanoSet,
      (ab.1 : ZMod (2 ^ 2 + 2 + 1)) - (ab.2 : ZMod (2 ^ 2 + 2 + 1)) = x := by
  intro x hx
  rw [Fintype.existsUnique_iff_card_one]
  revert x
  decide

-- The seven translates of `{0, 1, 3}` form the Fano plane: seven lines of three points, three
-- lines through each point.
example : (univ.image fun ℓ : ZMod (2 ^ 2 + 2 + 1) => ℓ +ᵥ fanoSet).card = 7 ∧
    (∀ x : ZMod (2 ^ 2 + 2 + 1),
      (univ.filter fun ℓ : ZMod (2 ^ 2 + 2 + 1) => x ∈ ℓ +ᵥ fanoSet).card = 3) := by
  obtain ⟨-, h7, -, h3, -⟩ := perfectDifferenceSet_translates_projectivePlane rfl fanoSet_perfect
  exact ⟨h7, h3⟩

-- As a `Configuration.ProjectivePlane`, the Fano plane has order `2`.
example : letI := translateProjectivePlane le_rfl rfl fanoSet_perfect
    Configuration.ProjectivePlane.order (ZMod (2 ^ 2 + 2 + 1)) (TranslateLine fanoSet) = 2 :=
  order_translateProjectivePlane le_rfl rfl fanoSet_perfect

-- The lines `1 +ᵥ {0, 1, 3} = {1, 2, 4}` and `5 +ᵥ {0, 1, 3} = {5, 6, 1}` meet only at `1`.
example : ((1 : ZMod (2 ^ 2 + 2 + 1)) +ᵥ fanoSet) ∩ ((5 : ZMod (2 ^ 2 + 2 + 1)) +ᵥ fanoSet) =
    {1} := by
  decide

example : (((1 : ZMod (2 ^ 2 + 2 + 1)) +ᵥ fanoSet) ∩
    ((5 : ZMod (2 ^ 2 + 2 + 1)) +ᵥ fanoSet)).card = 1 :=
  card_vadd_finset_inter_vadd_finset_eq_one (ℓ := 1) (ℓ' := 5) fanoSet_perfect (by decide)

-- The points `2` and `6` lie on exactly one common line, `6 +ᵥ {0, 1, 3} = {6, 0, 2}`.
example : ∃! ℓ : ZMod (2 ^ 2 + 2 + 1), 2 ∈ ℓ +ᵥ fanoSet ∧ 6 ∈ ℓ +ᵥ fanoSet :=
  existsUnique_mem_vadd_finset_and_mem (x := 2) (y := 6) fanoSet_perfect (by decide)

example : (6 : ZMod (2 ^ 2 + 2 + 1)) +ᵥ fanoSet = {6, 0, 2} := by
  decide

-- `{0, 1, 2}` is no perfect difference set modulo `7`: `1 = 1 - 0 = 2 - 1`.
example : ¬ ∀ x : ZMod 7, x ≠ 0 →
    (univ.filter fun ab : ({0, 1, 2} : Finset (ZMod 7)) × ({0, 1, 2} : Finset (ZMod 7)) =>
      (ab.1 : ZMod 7) - (ab.2 : ZMod 7) = x).card = 1 := by
  decide

-- Without unique differences two translates may share more than one point: `{0, 1, 2}` and its
-- translate by `1` share `1` and `2`.
example : (((0 : ZMod 7) +ᵥ ({0, 1, 2} : Finset (ZMod 7))) ∩
    ((1 : ZMod 7) +ᵥ ({0, 1, 2} : Finset (ZMod 7)))).card = 2 := by
  decide

-- Every point lies on `|D|` translates of any finite set, here `D = {0, 1, 2}` modulo `7`.
example : (univ.filter fun ℓ : ZMod 7 => (4 : ZMod 7) ∈ ℓ +ᵥ ({0, 1, 2} : Finset (ZMod 7))).card =
    3 := by
  rw [card_filter_mem_vadd_finset]
  rfl

-- The perfect difference set `{0, 1, 4, 6}` modulo `13 = 3 ^ 2 + 3 + 1` (order `3`).
abbrev orderThreeSet : Finset (ZMod (3 ^ 2 + 3 + 1)) := {0, 1, 4, 6}

theorem orderThreeSet_perfect : ∀ x : ZMod (3 ^ 2 + 3 + 1), x ≠ 0 →
    ∃! ab : orderThreeSet × orderThreeSet,
      (ab.1 : ZMod (3 ^ 2 + 3 + 1)) - (ab.2 : ZMod (3 ^ 2 + 3 + 1)) = x := by
  intro x hx
  rw [Fintype.existsUnique_iff_card_one]
  revert x
  decide

-- Its thirteen translates have four points each, and four of them pass through every point.
example : (univ.image fun ℓ : ZMod (3 ^ 2 + 3 + 1) => ℓ +ᵥ orderThreeSet).card = 13 ∧
    (∀ ℓ : ZMod (3 ^ 2 + 3 + 1), (ℓ +ᵥ orderThreeSet).card = 4) ∧
    (∀ x : ZMod (3 ^ 2 + 3 + 1),
      (univ.filter fun ℓ : ZMod (3 ^ 2 + 3 + 1) => x ∈ ℓ +ᵥ orderThreeSet).card = 4) := by
  obtain ⟨-, h13, h4, h4', -⟩ :=
    perfectDifferenceSet_translates_projectivePlane rfl orderThreeSet_perfect
  exact ⟨h13, h4, h4'⟩

-- As a `Configuration.ProjectivePlane`, it has order `3`.
example : letI := translateProjectivePlane (by norm_num) rfl orderThreeSet_perfect
    Configuration.ProjectivePlane.order (ZMod (3 ^ 2 + 3 + 1)) (TranslateLine orderThreeSet) = 3 :=
  order_translateProjectivePlane (by norm_num) rfl orderThreeSet_perfect

end MathlibExtTest.Combinatorics.Additive.DifferenceSetProjectivePlane
