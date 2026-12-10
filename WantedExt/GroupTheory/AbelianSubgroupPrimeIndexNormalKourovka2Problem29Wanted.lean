/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Proper abelian subgroups in normal subgroups of prime index (Kourovka Notebook Problem 2.29)

Kourovka Notebook, Archive of Solved Problems, Problem 2.29 (P. G. Kontorovich, V. T. Nagrebetskiĭ):
does the class of finite groups in which every proper abelian subgroup is contained in a proper
normal subgroup coincide with the class of finite groups in which every proper abelian subgroup is
contained in a proper normal subgroup of prime index?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Index
public import MathlibExt.GroupTheory.AbelianSubgroupPrimeIndexNormalKourovka2Problem29

@[expose] public section

namespace MathlibExt.GroupTheory.AbelianSubgroupPrimeIndexNormalKourovka2Problem29Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.29 (P. G.
Kontorovich, V. T. Nagrebetskiĭ). UnsolvedMath record UM-00700104 (`KOU-2.29`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

"The classes coincide" is stated as an equivalence for every finite group in `Type`; the second
class is contained in the first, so the content is a group in the first class but not in the second.
Prime index is `N.index.Prime`.
-/

end MathlibExt.GroupTheory.AbelianSubgroupPrimeIndexNormalKourovka2Problem29Wanted
