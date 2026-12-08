/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Quasi-nilpotent and Γ-quasi-nilpotent finite groups (Kourovka Notebook Problem 2.3)

Kourovka Notebook, Archive of Solved Problems, Problem 2.3 (Ya. G. Berkovich, M. I. Kravchuk): a
finite group is quasi-nilpotent (`Γ`-quasi-nilpotent) if any two of its (maximal) subgroups `A` and
`B` satisfy `A ≤ B`, or `B ≤ A`, or `N_A(A ∩ B) ≠ A ∩ B ≠ N_B(A ∩ B)`. Do the classes of
quasi-nilpotent and `Γ`-quasi-nilpotent groups coincide?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Atoms
public import MathlibExt.GroupTheory.QuasiNilpotentMaximalSubgroupsKourovka2Problem3

@[expose] public section

namespace MathlibExt.GroupTheory.QuasiNilpotentMaximalSubgroupsKourovka2Problem3Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.3 (Ya. G.
Berkovich, M. I. Kravchuk). UnsolvedMath record UM-00700082 (`KOU-2.3`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

This is the Berkovich-Kravchuk notion, not the quasinilpotent groups of the generalized Fitting
subgroup. `N_A(X) = N_G(X) ∩ A` and maximal subgroups are coatoms. "The classes coincide" is stated
as an equivalence for every finite group in `Type`. The refutation is one explicit group of order
96, whose verification is an argument about its subgroups, not a decision procedure on a small
object.
-/


end MathlibExt.GroupTheory.QuasiNilpotentMaximalSubgroupsKourovka2Problem3Wanted
