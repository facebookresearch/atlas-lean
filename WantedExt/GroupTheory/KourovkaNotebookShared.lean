/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Shared group-theoretic definitions for Kourovka Notebook WantedExt statements

Definitions used by more than one `WantedExt` module that states a resolved Kourovka Notebook
problem: chief factors, Fitting height, composition factors, conjugacy separability, residually
finite `p`-groups, the restricted wreath product, Skiba's `σ`-notions (partitions of the
primes, `σ`-primary integers, `σ`-subnormal subgroups, `σ`-nilpotent and `σ`-soluble groups), and
verbal subgroups (Problems 2.43, 8.18).
The chief factors, prime partitions, σ-primary integers, σ-subnormal subgroups and σ-soluble
groups are imported from
`MathlibExt.GroupTheory.SigmaSubnormal`, the σ-nilpotent groups from
`MathlibExt.GroupTheory.SigmaNilpotent`, the bound on the Fitting height from
`MathlibExt.GroupTheory.FittingHeight`, and residually finite `p`-groups from
`MathlibExt.GroupTheory.ResiduallyFiniteP`. The Fitting subgroup and the free
soluble groups are `fittingSubgroup` and `FreeSolubleGroup` of the Kourovka 17.40 and 1.89
entries.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Order.CompletePartialOrder
public import MathlibExt.GroupTheory.FittingHeight
public import MathlibExt.GroupTheory.KourovkaCompositionFactor
public import MathlibExt.GroupTheory.ResiduallyFiniteP
public import MathlibExt.GroupTheory.SigmaNilpotent
public import MathlibExt.GroupTheory.SigmaSubnormal
public import MathlibExt.GroupTheory.KourovkaNotebookSharedDefs

@[expose] public section

namespace MathlibExt.GroupTheory.KourovkaNotebookShared

end MathlibExt.GroupTheory.KourovkaNotebookShared
