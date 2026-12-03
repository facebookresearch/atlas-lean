/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Source record `KOU-17.94`
# Kervaire's conjecture (Kourovka 17.94)

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 17.94.
-/
module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.KervaireConjectureWanted

universe u

/-- Kervaire's conjecture (Kourovka 17.94, the negative answer to the well-known question): for
every nontrivial group `G`, the free product `ℤ ∗ G` is not the normal closure of a single
element. -/
def conjecture : Prop :=
  ∀ (G : Type u) [Group G], Nontrivial G →
    ∀ w : Monoid.Coprod (Multiplicative ℤ) G, Subgroup.normalClosure {w} ≠ ⊤

-- Carried source audit `KOU-17.94` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Z*G is never the normal closure of one element for nontrivial G. Kourovka 17.94
(v49 and v50): 'No, it cannot (AI solution confirmed by N. V. Bogachev)'. Target encodes the
negative answer, so it is claimed to hold. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: The Kourovka Notebook, 21st edition,
arXiv:1401.0300v50 (2 November 2026), https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/KervaireConjecture`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GroupTheory.KervaireConjectureWanted
