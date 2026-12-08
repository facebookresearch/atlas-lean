/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite groups separating cyclic subgroups (Kourovka Notebook Problem 8.73)

Kourovka Notebook, Archive of Solved Problems, Problem 8.73 (J. G. Thompson): a finite group `G`
separates cyclic subgroups if for any cyclic subgroups `A` and `B` there is `g ∈ G` with `A ∩ B^g =
1`. Is it true that `G` separates cyclic subgroups if and only if `G` has no non-trivial cyclic
normal subgroups?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Basic.Finite.Defs
public import MathlibExt.GroupTheory.SeparatesCyclicSubgroupsKourovka8Problem73

@[expose] public section

namespace MathlibExt.GroupTheory.SeparatesCyclicSubgroupsKourovka8Problem73Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 8.73 (J. G.
Thompson). UnsolvedMath record UM-00700521 (`KOU-8.73`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Cyclic subgroups are `Subgroup.zpowers a`; `B^g = g⁻¹ B g = ⟨g⁻¹ b g⟩`. The target is the "if and
only if" over all finite groups `G : Type`. The direction "separates ⇒ no non-trivial cyclic normal
subgroup" is elementary (take `A = B = N`), so the refutation is a finite group without non-trivial
cyclic normal subgroups that does not separate cyclic subgroups.
-/

end MathlibExt.GroupTheory.SeparatesCyclicSubgroupsKourovka8Problem73Wanted
