/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-20.57`), CC BY 4.0.
# Periodic groups whose finite subgroups lie in finite alternating subgroups

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 20.57 (V. D. Mazurov).

A group is periodic if every element has finite order, and locally finite if every finite subset
generates a finite subgroup. A finite alternating group is `Aₙ = alternatingGroup (Fin n)`.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.OrderOfElement
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka20Problem57Wanted

/-- Kourovka 20.57: a periodic group in which every finite subgroup is contained in a subgroup
isomorphic to a finite alternating group is locally finite. -/
def conjecture : Prop :=
  ∀ (G : Type) [Group G], (∀ g : G, IsOfFinOrder g) →
    (∀ K : Subgroup G, (K : Set G).Finite →
      ∃ L : Subgroup G, K ≤ L ∧ ∃ n : ℕ, Nonempty (L ≃* alternatingGroup (Fin n))) →
      ∀ s : Set G, s.Finite → (Subgroup.closure s : Set G).Finite

-- Carried source audit `KOU-20.57` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): No, not always (confirmed by V. D. Mazurov), new in v50. Kourovka Notebook v50
(2 Nov 2026), Problem 20.57 marked solved: see note; entry status dated 2026-10-20 cites the v48
(6 Oct) revision. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: The Kourovka Notebook, 21st edition, arXiv:1401.0300v50 (2
November 2026), https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/Kourovka20Problem57`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.GroupTheory.Kourovka20Problem57Wanted
