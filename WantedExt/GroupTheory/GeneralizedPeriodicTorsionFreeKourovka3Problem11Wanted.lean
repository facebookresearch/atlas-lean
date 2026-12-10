/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Torsion-free groups of generalized periodic elements (Kourovka Notebook Problem 3.11)

Kourovka Notebook, Archive of Solved Problems, Problem 3.11 (Yu. M. Gorchakov): an element `g` of a
group `G` is said to be generalized periodic if there exist `x₁, …, xₙ ∈ G` such that `x₁⁻¹ g x₁ ⋯
xₙ⁻¹ g xₙ = 1`. Does there exist a finitely generated torsion-free group all of whose elements are
generalized periodic?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.GroupTheory.GeneralizedPeriodicTorsionFreeKourovka3Problem11

@[expose] public section

namespace MathlibExt.GroupTheory.GeneralizedPeriodicTorsionFreeKourovka3Problem11Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.11 (Yu. M.
Gorchakov). UnsolvedMath record UM-00700165 (`KOU-3.11`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

The group is required to be non-trivial (the trivial group would qualify vacuously) and `n ≥ 1` (the
empty product is `1`). Torsion-free: non-identity elements have infinite order.
-/



end MathlibExt.GroupTheory.GeneralizedPeriodicTorsionFreeKourovka3Problem11Wanted
