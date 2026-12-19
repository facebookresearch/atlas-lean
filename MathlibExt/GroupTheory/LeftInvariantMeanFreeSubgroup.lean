/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupNotLeftInvariantMean
public import MathlibExt.GroupTheory.LeftInvariantMeanQuotient
public import MathlibExt.GroupTheory.LeftInvariantMeanSubgroup

/-!
# Groups containing a free subgroup of rank two

A left-invariant mean on a group restricts to its subgroups and passes along group
isomorphisms. The free group of rank two admits none, so neither does any group containing a
subgroup isomorphic to it.

## Main results

* `MetaMathlibExt.not_nonempty_leftInvariantMean_of_mulEquiv_freeGroup`: a group with a
  subgroup isomorphic to the free group on two generators admits no left-invariant mean.

## References

* Clara Löh, *Group Cohomology*, Universität Regensburg, July 30, 2019, Example 2.1.15 and
  Proposition 2.1.16(1) and (2), pp. 73–74. We use the left-translation convention of
  `LeftInvariantMean`.
-/

@[expose] public section

namespace MetaMathlibExt

/-- **A group containing a free subgroup of rank two admits no left-invariant mean.** Let `G`
be a group and `H` a subgroup of `G` that is free of rank two: there is a group isomorphism
from `H` to the free group `FreeGroup (Fin 2)` on two generators. Then `G` admits no
left-invariant mean.

Source: derived here from the free group of rank two (Clara Löh, *Group Cohomology*,
Universität Regensburg, July 30, 2019, Example 2.1.15, pp. 73–74) and the passage of invariant
means to subgroups and to surjective images (the same notes, Proposition 2.1.16(1) and (2),
p. 74). -/
theorem not_nonempty_leftInvariantMean_of_mulEquiv_freeGroup {G : Type*} [Group G]
    (H : Subgroup G) (hH : Nonempty (H ≃* FreeGroup (Fin 2))) :
    ¬ Nonempty (LeftInvariantMean G) := by
  intro hm
  obtain ⟨e⟩ := hH
  exact not_nonempty_leftInvariantMean_freeGroup_rank_two
    (nonempty_leftInvariantMean_of_surjective e.toMonoidHom e.surjective
      (nonempty_leftInvariantMean_of_subgroup H hm))

end MetaMathlibExt

end
