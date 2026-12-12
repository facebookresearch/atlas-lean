/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Hall's verbal finiteness conjecture, relatively free case (Kourovka Notebook Problem 12.31)

Kourovka Notebook, Archive of Solved Problems, Problem 12.31 (S. V. Ivanov): for relatively free
groups `G`, prove or disprove P. Hall's conjecture: if a word `v` takes only finitely many values on
`G`, then the verbal subgroup `v(G)` is finite.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Relatively free groups -/

@[expose] public section

namespace MathlibExt.GroupTheory.HallVerbalFinitenessRelativelyFreeKourovka12Problem31Wanted

/-- **Relatively free group.** A group $G$ is relatively free if it has a family $(x_i)_{i \in I}$
of elements that generates $G$ such that for every family $(y_i)_{i \in I}$ of elements of $G$
there is an endomorphism $\varphi$ of $G$ with $\varphi(x_i) = y_i$ for all $i \in I$.

Equivalently, $G$ is free on $(x_i)$ in the variety of groups it generates. -/
def IsRelativelyFree (G : Type*) [Group G] : Prop :=
  ∃ (ι : Type) (x : ι → G), Subgroup.closure (Set.range x) = ⊤ ∧
    ∀ y : ι → G, ∃ φ : G →* G, ∀ i, φ (x i) = y i

end MathlibExt.GroupTheory.HallVerbalFinitenessRelativelyFreeKourovka12Problem31Wanted
