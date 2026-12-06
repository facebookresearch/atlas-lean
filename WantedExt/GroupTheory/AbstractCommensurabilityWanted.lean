/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Commensurability of abstract groups
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AbstractCommensurabilityWanted

/-- Abstract groups are commensurable if they have isomorphic finite-index subgroups. -/
def Commensurable (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (A : Subgroup G) (B : Subgroup H),
    A.FiniteIndex ∧ B.FiniteIndex ∧ Nonempty (A ≃* B)

/-- Abstract groups are weakly commensurable if finite-index subgroups have isomorphic
quotients by finite normal subgroups. -/
def WeaklyCommensurable (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (A : Subgroup G) (B : Subgroup H), A.FiniteIndex ∧ B.FiniteIndex ∧
    ∃ (N : Subgroup A) (M : Subgroup B) (_ : N.Normal) (_ : M.Normal),
      Finite N ∧ Finite M ∧ Nonempty ((A ⧸ N) ≃* (B ⧸ M))

/-- Commensurable abstract groups are weakly commensurable: take the finite normal
subgroups to be trivial. The groups may have different carrier types and universes;
normality of the finite kernels is required only within the finite-index subgroups.
Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg, summer semester
2022, version of July 29, 2022, Definition 4.4.6,
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
public theorem_wanted commensurable_implies_weaklyCommensurable
    (G H : Type*) [Group G] [Group H] (h : Commensurable G H) :
    WeaklyCommensurable G H

end MathlibExt.GroupTheory.AbstractCommensurabilityWanted
