/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.LargeGroup
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section

namespace MathlibExt.GroupTheory.LargeGroupWanted

universe u

/-- A group is large if and only if a finite-index subgroup surjects onto a free group
of rank at least two, possibly infinite. The predicate `Group.IsLarge` uses rank two;
the equivalent formulation allows an arbitrary basis, since all but two basis elements
can be killed.

Source: M. R. Bridson and H. Wilton, *The triviality problem for profinite completions*,
Inventiones Mathematicae 202 (2015), no. 2, 839–874,
[doi:10.1007/s00222-015-0578-8](https://doi.org/10.1007/s00222-015-0578-8),
[arXiv:1401.2273v3](https://arxiv.org/abs/1401.2273v3), Section 1. -/
theorem_wanted isLarge_iff_exists_surjective_freeGroup (G : Type u) [Group G] :
    Group.IsLarge G ↔
      ∃ (H : Subgroup G) (α : Type u), H.FiniteIndex ∧ 2 ≤ Cardinal.mk α ∧
        ∃ f : H →* FreeGroup α, Function.Surjective f

end MathlibExt.GroupTheory.LargeGroupWanted
