/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SylverCoinageFour

/-! # Checks for unique replies and partners in Sylver Coinage after four -/

open MetaMathlibExt

-- Boundary case `x = 5`: any winning legal reply to `{4, 5}` satisfies `q % 4 = 3`.
example {q : ℕ} (hq : q ∈ sylverLegalMoves {4, 5})
    (hP : IsSylverPPosition {4, 5, q}) : q % 4 = 3 :=
  (existsUnique_sylver_response_four_odd (by decide : 5 ≤ 5) (by decide)).2 q hq hP

-- Odd `x = 7 ≡ 3 (mod 4)`: any winning legal reply to `{4, 7}` satisfies `q % 4 = 1`.
example {q : ℕ} (hq : q ∈ sylverLegalMoves {4, 7})
    (hP : IsSylverPPosition {4, 7, q}) : q % 4 = 1 :=
  (existsUnique_sylver_response_four_odd (by decide : 5 ≤ 7) (by decide)).2 q hq hP

-- Boundary case `q = 5`: `{4, 5}` is an N-position and has a unique odd partner.
example : IsSylverNPosition {4, 5} :=
  (sylver_four_pair_existsUnique (by decide : 3 < 5) (by decide)).1

-- Partner uniqueness for `q = 7` via `sylver_four_pair_existsUnique`.
example : ∃! x, Odd x ∧ IsSylverNPosition {4, x} ∧ IsSylverPPosition {4, 7, x} :=
  (sylver_four_pair_existsUnique (by decide : 3 < 7) (by decide)).2

-- Uniqueness of the odd partner of `q = 9` via `existsUnique_sylver_four_odd_partner`.
example {x y : ℕ} (hx : Odd x ∧ IsSylverNPosition {4, x} ∧ IsSylverPPosition {4, x, 9})
    (hy : Odd y ∧ IsSylverNPosition {4, y} ∧ IsSylverPPosition {4, y, 9}) : x = y := by
  obtain ⟨z, _, hz⟩ := existsUnique_sylver_four_odd_partner (by decide : 3 < 9) (by decide)
  exact (hz x hx).trans (hz y hy).symm
