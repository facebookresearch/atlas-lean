/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-17.34`), CC BY 4.0.
# Dominions of divisible subgroups in torsion-free nilpotent quasivarieties

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 17.34 (A. I. Budkin).
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.OrderOfElement
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka17Problem34Wanted

universe u

/-- `B` lies in the quasivariety `N_c`: torsion-free nilpotent of class at most `c`. -/
def InNc (c : ℕ) (B : Type) [Group B] : Prop :=
  (∀ b : B, b ≠ 1 → orderOf b = 0) ∧ Subgroup.upperCentralSeries B c = ⊤

/-- `a` lies in the dominion of `H` in `A` relative to `N_c`: any two homomorphisms from `A` to a
group of `N_c` that agree on `H` agree at `a`. -/
def InDominion (c : ℕ) {A : Type} [Group A] (H : Subgroup A) (a : A) : Prop :=
  ∀ (B : Type) [Group B], InNc c B → ∀ f g : A →* B, (∀ h ∈ H, f h = g h) → f a = g a

/-- For every group `A ∈ N_c` and every divisible subgroup `H` of `A` (each element has an `n`-th
root in `H` for every `n ≥ 1`), the dominion of `H` in `N_c` equals `H`. -/
def conjecture : Prop :=
  ∀ (c : ℕ) (A : Type) [Group A], InNc c A → ∀ H : Subgroup A,
    (∀ h ∈ H, ∀ n : ℕ, 0 < n → ∃ k ∈ H, k ^ n = h) → ∀ a : A, InDominion c H a → a ∈ H

-- Carried source audit `KOU-17.34` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Yes (confirmed by A. I. Budkin), new in v50. Kourovka Notebook v50 (2 Nov 2026),
Problem 17.34 marked solved: see note; entry status dated 2026-10-20 cites the v48 (6 Oct)
revision. This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: The Kourovka Notebook, 21st edition, arXiv:1401.0300v50 (2 November
2026), https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/Kourovka17Problem34`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GroupTheory.Kourovka17Problem34Wanted
