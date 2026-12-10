/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# `N⁰`-groups and `Ñ`-groups (Kourovka Notebook Problem 1.38)

Kourovka Notebook, Archive of Solved Problems, Problem 1.38 (Sh. S. Kemkhadze): an `N⁰`-group is a
group in which every cyclic subgroup is a term of some normal system of the group. Is every
`N⁰`-group an `Ñ`-group?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Order.CompletePartialOrder
public import MathlibExt.GroupTheory.NZeroGroupNTildeGroupKourovka1Problem38

@[expose] public section

namespace MathlibExt.GroupTheory.NZeroGroupNTildeGroupKourovka1Problem38Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.38 (Sh. S.
Kemkhadze). UnsolvedMath record UM-00700033 (`KOU-1.38`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A normal system (Kurosh and Chernikov) is a chain of subgroups closed under arbitrary joins and
meets (hence containing `1` and `G`) whose jumps `A < B` have `A` normal in `B`. An `Ñ`-group, not
defined in the problem, is defined as in M. I. Kargapolov and Ju. I. Merzljakov, Fundamentals of the
Theory of Groups (Springer GTM 62, 1979), §22.1, the book the Notebook cites for `Ñ` in Problem
8.15: every subgroup is a member of some subnormal system (that book's name for a complete chain
with normal jumps, the Notebook's normal system). The Archive's answer exhibits free groups, which
have central systems and so are `N⁰`-groups, but are not `Ñ`-groups.
-/


end MathlibExt.GroupTheory.NZeroGroupNTildeGroupKourovka1Problem38Wanted
