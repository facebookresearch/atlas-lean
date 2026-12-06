# Central series and nilpotent groups

The upper central series and the characterization of nilpotency class through iterated commutators, with the description of the commutator subgroup as the smallest normal subgroup with abelian quotient. Commutators are $[x, y] = x y x^{-1} y^{-1}$. The lower central series, the nilpotency class, closure of nilpotency under subgroups, quotients and central extensions, and the characterizations of finite nilpotent groups through normalizers, maximal subgroups and Sylow subgroups are proved in Mathlib and linked below. The [definition of a nilpotent group](../../nilpotent-group.md) and the [nontriviality of its center](../../nilpotent-group-nontrivial-center.md) are in the folder on commutators and Engel conditions; the Fitting subgroup is in the folder on Fitting and Frattini structure.

- [Upper central series](upper-central-series.md)
- [Nilpotency class at most m through iterated commutators](nilpotency-class-through-iterated-commutators.md)
- [A quotient is abelian exactly when the normal subgroup contains the commutator subgroup](a-quotient-is-abelian-exactly-when-the-normal-subgroup-contains-the-commutator-subgroup.md)

## In Mathlib

- [Lower central series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent/LowerCentralSeries.lean#L61 "Subgroup.lowerCentralSeries")
- [A group is nilpotent exactly when its lower central series reaches the identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L391 "Subgroup.nilpotent_iff_lowerCentralSeries")
- [Nilpotency class](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L407 "Group.nilpotencyClass")
- [The lower central series reaches the identity at the nilpotency class](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L502 "Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le")
- [The upper central series reaches the group at the nilpotency class](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L432 "Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le")
- [Subgroups of nilpotent groups are nilpotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L533 "Subgroup.isNilpotent")
- [Surjective images of nilpotent groups are nilpotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L611 "Group.nilpotent_of_surjective")
- [A group mapping onto a nilpotent group with central kernel is nilpotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L582 "Subgroup.isNilpotent_of_ker_le_center")
- [Nilpotency class of a central extension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L596 "Group.nilpotencyClass_le_of_ker_le_center")
- [Nilpotent groups are solvable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L963 "Group.IsNilpotent.to_isSolvable")
- [Nilpotent groups satisfy the normalizer condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L993 "Group.normalizerCondition_of_isNilpotent")
- [Characterizations of finite nilpotent groups](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1105 "Group.isNilpotent_of_finite_tfae")
- [A nontrivial normal subgroup of a nilpotent group meets the center nontrivially](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L874 "Group.IsNilpotent.inf_center_ne_bot_of_normal")
- [A finite nilpotent group has a normal subgroup of every order dividing the group order](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1157 "Group.IsNilpotent.exists_normal_card_eq_of_dvd_card")
- [Elements of coprime orders commute in a nilpotent group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1014 "Group.IsNilpotent.commute_of_orderOf_coprime")
- [The commutator of two characteristic subgroups is characteristic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Commutator/Basic.lean#L379 "Subgroup.commutator_characteristic")

- [Left Normed Commutator](left-normed-commutator.md)
