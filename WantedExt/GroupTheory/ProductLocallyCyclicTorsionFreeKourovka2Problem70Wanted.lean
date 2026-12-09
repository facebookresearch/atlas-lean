/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Products of two locally cyclic torsion-free groups (Kourovka Notebook Problem 2.70)

Kourovka Notebook, Archive of Solved Problems, Problem 2.70 (N. F. Sesekin): (a) let a group `G` be
the product of two subgroups `A` and `B`, each of which is locally cyclic and torsion-free. Prove
that either `A` or `B` has a non-trivial subgroup that is normal in `G`. (b) Characterize the groups
that can be factorized in this way.

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.GroupTheory.ProductLocallyCyclicTorsionFreeKourovka2Problem70`, along with its other
import `Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.ProductLocallyCyclicTorsionFreeKourovka2Problem70
