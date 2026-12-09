/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Modularity of the lattice of group topologies (Kourovka Notebook Problem 14.4)

Kourovka Notebook, Problem 14.4 (V. I. Arnautov): (a) is there a nilpotent group `G` whose lattice
`𝓛(G)` of all group topologies is not modular? (b) is `𝓛(G)` non-modular for every countable
nilpotent non-abelian group `G`?

This module re-exports the proved statement from
`MathlibExt.GroupTheory.LatticeOfGroupTopologiesModularKourovka14Problem4NilpotentGroupTopologyLatticeNotModularHolds`,
along with `Batteries.Util.ProofWanted` and
`MathlibExt.GroupTheory.LatticeOfGroupTopologiesModularKourovka14Problem4`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.LatticeOfGroupTopologiesModularKourovka14Problem4
public import MathlibExt.GroupTheory.LatticeOfGroupTopologiesModularKourovka14Problem4NilpotentGroupTopologyLatticeNotModularHolds

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 14.4 (V. I. Arnautov). UnsolvedMath record
UM-00700989 (`KOU-14.4`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`𝓛(G)` is the lattice of all (not necessarily Hausdorff) group topologies, Mathlib's `GroupTopology
G`; modularity does not depend on the direction of the order. In (b) "countable" is read as
countably infinite, as in the resolving paper: for a finite group the group topologies correspond to
normal subgroups, a modular lattice, so with finite groups (b) would fail for `Q₈`.
-/
