/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kernels and complements of Frobenius groups (Kourovka Notebook Problem 6.53)

Kourovka Notebook, Archive of Solved Problems, Problem 6.53 (V. P. Shunkov): a group G = F ⋊ H is a
Frobenius group with kernel F and complement H if H ∩ Hᵍ = 1 for any g ∈ G \ H and F \ {1} = G \ ⋃
Hᵍ. What can be said about the kernel and the complement of a Frobenius group? In particular, which
groups can be kernels? complements?

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53EmbedsInFrobeniusKernelWithRightOrderableComplementHolds`,
along with its other imports.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Ker
public import WantedExt.GroupTheory.FrobeniusGroupShared
public import MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53
public import MathlibExt.GroupTheory.FrobeniusKernelComplementKourovka6Problem53EmbedsInFrobeniusKernelWithRightOrderableComplementHolds
