/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Transfer to a central subgroup is a power map

For a subgroup of the center of a finite group, the transfer of the identity,
viewed as an element of the ambient group, is the index-power map.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Transfer

@[expose] public section

namespace MathlibExt.GroupTheory.TransferCentralSubgroupWanted

open scoped IsMulCommutative

/-- **Transfer to a central subgroup is a power map.** Let `H` be a subgroup of the center
of a finite group `G`. The transfer `V : G →* H` of the identity of `H`, viewed as an
element of `G`, sends each `g : G` to `g ^ H.index`. The abelian hypothesis on `H` is the
source's condition for the transfer to be defined; it follows from centrality.

Sources: Keith Conrad, *Semidirect Products*, Appendix A (after Remark A.3); Marston
D. E. Conder, Jozef Širáň and Thomas W. Tucker, *The genera, reflexibility and simplicity
of regular maps*, J. Eur. Math. Soc. 12 (2010), Theorem 2.2. -/
public theorem_wanted transferCentralSubgroupEqPow {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [IsMulCommutative H] (hH : H ≤ Subgroup.center G) (g : G) :
    ((MonoidHom.transfer (MonoidHom.id H) g : H) : G) = g ^ H.index

end MathlibExt.GroupTheory.TransferCentralSubgroupWanted
