/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# OEIS A113250
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA113250Wanted

/-! Source record `FC-OeisA113250`, ported from FormalConjectures
`OEIS/113250.lean` and checked against oeis.org/A113250. Fourth-order
recurrence (`m = 4` family member); odd-indexed terms are perfect
squares. Test evaluations omitted (proofs live upstream). Status:
claimed to hold (unrefereed) (formal proof referenced upstream). -/

/-- The recurrence with initial values `-1, 4, 32, 64`. -/
def a : ℕ → ℤ
| 0 => -1
| 1 => 4
| 2 => 32
| 3 => 64
| n + 4 => -4 * a (n + 3) + 64 * a (n + 1) + 256 * a n

/-- Odd-indexed terms are perfect squares. -/
def conjecture : Prop :=
  ∀ n : ℕ, IsSquare (a (2 * n + 1))

/--
Claimed to hold (unrefereed): Polarity is claimed to hold. A public Lean proof of the identical FC statement exists
(identical definition and target), using a short argument: the odd-indexed subsequence satisfies
a 3-term recurrence matched by y^2. A numerical check confirms a(2n+1) is a square for n < 299.
The pinned KitaKen1 proof is recorded as a result reference for the registered proposition. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: OEIS A113250, https://oeis.org/A113250; Formal Conjectures OEIS/113250.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/OEIS/113250.lean;
KitaKen1/oeis-a113249-family-square-terms-lean, OeisA113249FamilyFC.lean, theorem
oeis_a113250_conjecture_solved (commit 9b999db),
https://github.com/KitaKen1/oeis-a113249-family-square-terms-lean/blob/9b999db08344184285e8050c2722c845fd5f5309/lean/OeisA113249FamilyFC.lean.
Moved from `OpenConjectures/NumberTheory/OeisA113250`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.OeisA113250Wanted
