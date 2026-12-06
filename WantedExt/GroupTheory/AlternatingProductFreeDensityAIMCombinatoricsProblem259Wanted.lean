/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Product-free subsets of alternating groups have density o(1) (AIM additive comb., Problem 4.3)

AIM workshop Recent trends in additive combinatorics, Problem 4.3 (V. Sós): let `P` be a
product-free subset of a group `G` with `|G| = n` (the list prints 'an abelian group', then turns to
`G = Aₙ`). How large can `P` be? For abelian groups one has `|P| ≥ 2n/7` (Alon-Kleitman), which is
sharp. The case `G = Aₙ` is already interesting, and Green conjectures that in this case `|P| =
o(|Aₙ|)`.

This module re-exports the proved statement from
`MathlibExt.GroupTheory.AlternatingProductFreeDensityAIMCombinatoricsProblem259`, along with its
other imports `Batteries.Util.ProofWanted` and `MathlibExt.Algebra.Group.ProductFree`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.Group.ProductFree
public import MathlibExt.GroupTheory.AlternatingProductFreeDensityAIMCombinatoricsProblem259

/-!
Source: AIM workshop Recent trends in additive combinatorics (2004), problem list collected by E.
Croot and V. F. Lev, https://aimath.org/WWN/additivecomb/additivecomb.pdf, Problem 4.3 (V. Sós;
conjecture of B. Green). UnsolvedMath record UM-20001134 (`AIM-COMBINATORICS-0259`), dataset
ulamai/UnsolvedMath v1.8.0.

Product-free is MathlibExt's `Set.IsProductFree` (no `a, b ∈ P` with `a b ∈ P`, `a = b` allowed),
inside `alternatingGroup (Fin n)`. Green's conjecture is the formalized part; the open-ended 'how
large can `P` be' for general groups is not formalized.
-/
