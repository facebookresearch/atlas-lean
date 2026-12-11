/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Minimax groups

The maximal and minimal conditions on subgroups, and minimax groups: groups with a finite
subnormal series each of whose factors satisfies one of the two conditions. They are stated as
for Kourovka Notebook Problem 12.90 (J. S. Wilson) and keep that entry's namespace, so that
statements of other problems can use them from a proved library.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.90 (J. S.
Wilson). UnsolvedMath record UM-00700907 (`KOU-12.90`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted

/-- **Maximal condition on subgroups.** A group $G$ satisfies the maximal condition on subgroups
when every subgroup of $G$ is finitely generated. -/
def HasMaxCondition (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG

/-- **Minimal condition on subgroups.** A group $G$ satisfies the minimal condition on subgroups
when the order on subgroups of $G$ by inclusion is well-founded: every nonempty set of subgroups
of $G$ has a minimal element, equivalently there is no infinite strictly descending chain of
subgroups of $G$. -/
def HasMinCondition (G : Type*) [Group G] : Prop :=
  WellFoundedLT (Subgroup G)

/-- **Minimax groups.** A group $G$ is a minimax group when it has a finite subnormal series
$1 = H_0 \le H_1 \le \dots \le H_n = G$, with each $H_i$ normal in $H_{i+1}$, such that every
factor $H_{i+1}/H_i$ satisfies the maximal condition on subgroups or the minimal condition on
subgroups. -/
def IsMinimax (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (H : Fin (n + 1) → Subgroup G), H 0 = ⊥ ∧ H (Fin.last n) = ⊤ ∧
    ∀ i : Fin n, H i.castSucc ≤ H i.succ ∧
      ∃ _ : ((H i.castSucc).subgroupOf (H i.succ)).Normal,
        HasMaxCondition (H i.succ ⧸ (H i.castSucc).subgroupOf (H i.succ)) ∨
          HasMinCondition (H i.succ ⧸ (H i.castSucc).subgroupOf (H i.succ))

end MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted
