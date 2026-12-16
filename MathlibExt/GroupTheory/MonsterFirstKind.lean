/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Monsters of the first kind

A group is a monster of the first kind (V. P. Shunkov) when it is infinite, has an element of
order greater than `2`, and for every such element `a` and every proper subgroup `H` some
`g ∉ H` makes `a` and `g⁻¹ a g` generate the group.

## References

* E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka
  Notebook*, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 14.104.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104Wanted

/-- **Monster of the first kind.** A group $G$ is a *monster of the first kind* (V. P. Shunkov)
when $G$ is infinite, $G$ has an element of order greater than $2$, and for every element $a$ of
order greater than $2$ and every proper subgroup $H$ of $G$ there is $g \in G \setminus H$ such
that $a$ and $g^{-1} a g$ generate $G$. Here an element of infinite order counts as having order
greater than $2$. -/
def IsMonsterFirstKind (G : Type*) [Group G] : Prop :=
  Infinite G ∧ (∃ a : G, orderOf a ∉ ({1, 2} : Set ℕ)) ∧
    ∀ a : G, orderOf a ∉ ({1, 2} : Set ℕ) → ∀ H : Subgroup G, H ≠ ⊤ →
      ∃ g ∉ H, Subgroup.closure {a, g⁻¹ * a * g} = ⊤

end MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104Wanted
