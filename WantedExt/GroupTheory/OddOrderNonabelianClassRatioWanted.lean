/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kourovka Notebook Problem 21.88
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.OddOrderNonabelianClassRatioWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-21.88`), CC BY 4.0 (dataset id 2597), from ulamai/UnsolvedMath:
"Is there a finite non-abelian group G of odd order, with k(G) conjugacy
classes, such that k(G)/|G| = 1/17?" -/

/-- Kourovka Notebook Problem 21.88: existence of a finite non-abelian group of
odd order with `17 * k(G) = |G|`. -/
def conjecture : Prop :=
  ∃ (G : Type*) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G),
    (∃ a b : G, a * b ≠ b * a) ∧ Odd (Fintype.card G) ∧
      17 * Nat.card (ConjClasses G) = Fintype.card G

-- Carried source audit `KOU-21.88` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): Beyer de Ryke's Theorem 1.2 says no finite group of odd order has commuting
probability k(G)/|G| = 1/17. The Lean target (a non-abelian group of odd order with 17 k(G) =
|G|) is exactly the negated statement; non-abelian is redundant, since abelian groups have ratio
1. The current Kourovka Notebook issue marks 21.88 solved with answer 'No', citing this
preprint. The evidence is a preprint plus the editors' solved mark, with no journal version yet.
This records external mathematics; no external Lean proof was replayed or imported by this
migration. Source: B. Beyer de Ryke, The solution to Kourovka problem 21.88, arXiv:2608.03003 (4
Aug 2026), https://arxiv.org/abs/2608.03003; Khukhro and Mazurov (eds.), The Kourovka Notebook,
arXiv:1401.0300v49 (20 Oct 2026), Problem 21.88, https://arxiv.org/abs/1401.0300v49. Moved from
`OpenConjectures/GroupTheory/OddOrderNonabelianClassRatio`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.GroupTheory.OddOrderNonabelianClassRatioWanted
