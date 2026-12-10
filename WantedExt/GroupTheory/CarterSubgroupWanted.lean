/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section

namespace MathlibExt.GroupTheory.CarterSubgroupWanted

/-- **Carter subgroup.** The predicate on subgroups of a group `G` that holds exactly when
`K` is nilpotent as a group in its own right and is self-normalizing: `N_G(K) = K`.
The predicate is bundled with its defining equivalence. No finiteness or solubility
assumption is imposed on `G`.

Source: E. P. Vdovin,
[workshop notes on Carter subgroups](https://www.math.unipd.it/~detomi/workshop/vdovin.pdf),
opening paragraph, recalling R. W. Carter, *Nilpotent self-normalizing subgroups of soluble
groups*, Math. Z. 75 (1961), 136–139. -/
public def_wanted carterSubgroupPredicate (G : Type*) [Group G] :
    { P : Subgroup G → Prop // ∀ K : Subgroup G,
      P K ↔ Group.IsNilpotent K ∧ Subgroup.normalizer (K : Set G) = K }

end MathlibExt.GroupTheory.CarterSubgroupWanted
