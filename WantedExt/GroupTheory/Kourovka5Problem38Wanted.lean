/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-5.38`), CC BY 4.0.
# Direct products of finitely generated soluble Hopfian groups

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 5.38 (P. M. Neumann).

A group is Hopfian if every surjective endomorphism is injective (an automorphism).
-/
module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Finiteness
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka5Problem38Wanted

universe u

/-- `G` is Hopfian: every surjective endomorphism of `G` is injective. -/
def IsHopfian (G : Type*) [Group G] : Prop :=
  ∀ f : G →* G, Function.Surjective f → Function.Injective f

/-- Kourovka 5.38: if `A` and `B` are finitely generated soluble Hopfian groups, then `A × B` is
Hopfian. -/
def conjecture : Prop :=
  ∀ (A B : Type u) [Group A] [Group B], Group.FG A → Group.FG B →
    Group.IsSolvable A → Group.IsSolvable B → IsHopfian A → IsHopfian B → IsHopfian (A × B)

-- Carried source audit `KOU-5.38` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Yes (confirmed by M. Trombetti). Kourovka Notebook v50 (2 Nov 2026), Problem 5.38
marked solved: see note; entry status dated 2026-10-20 cites the v48 (6 Oct) revision. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: The Kourovka Notebook, 21st edition, arXiv:1401.0300v50 (2 November 2026),
https://arxiv.org/abs/1401.0300v50. Moved from `OpenConjectures/GroupTheory/Kourovka5Problem38`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GroupTheory.Kourovka5Problem38Wanted
