/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Locally pure-free abelian groups and summands isomorphic to ℤ (Kourovka Notebook Problem 3.22)

Kourovka Notebook, Archive of Solved Problems, Problem 3.22 (V. I. Kuz'minov): let `ξ` be a
projective system (over a directed set) of finitely generated free abelian groups. If all the
projections are epimorphisms and all the groups are non-zero, does it follow that `lim ξ ≠ 0`?
Equivalently, suppose every finite set of elements of an abelian group `A` is contained in a pure
finitely-generated free subgroup of `A`. Then does it follow that `A` has a direct summand
isomorphic to the infinite cyclic group?

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.22 (V. I.
Kuz'minov). UnsolvedMath record UM-00700176 (`KOU-3.22`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.GroupTheory.PureFreeSubgroupDirectSummandKourovka3Problem22`, along with its other
imports `Batteries.Util.ProofWanted` and `MathlibExt.GroupTheory.PureSubgroupSharedDefs`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.PureSubgroupSharedDefs
public import MathlibExt.GroupTheory.PureFreeSubgroupDirectSummandKourovka3Problem22
