# Basic structure of finite p-groups

The classification of nonabelian groups of order $p^3$ for odd $p$, with the facts about finite $p$-groups it uses: the order criterion, the nontrivial centre and groups of order $p^2$. The definition of $p$-groups, the fixed-point congruence, nilpotence and maximal subgroups of finite $p$-groups are proved in Mathlib and linked below. The Frattini subgroup and Burnside's basis theorem are in the folder on Frattini quotients, and solvability of finite $p$-groups in the folder on their composition series.

- [A finite group is a p-group exactly when its order is a power of p](a-finite-group-is-a-p-group-exactly-when-its-order-is-a-power-of-p.md)
- [A nontrivial finite p-group has nontrivial center](a-nontrivial-finite-p-group-has-nontrivial-center.md)
- [A group of order p² is abelian for a prime p](a-group-of-order-p-squared-is-abelian.md)
- [Nonabelian groups of order p³ for an odd prime p](nonabelian-groups-of-order-p-cubed.md)

## In Mathlib

- [p-group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PGroup.lean#L45 "IsPGroup")
- [The number of fixed points of a p-group acting on a finite set is congruent to the size of the set modulo p](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PGroup.lean#L314 "IsPGroup.card_modEq_card_fixedPoints")
- [A finite p-group is nilpotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1077 "IsPGroup.isNilpotent")
- [A finite p-group is simple exactly when it has order p](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PGroup.lean#L393 "IsPGroup.isSimpleGroup_iff_card_eq")
- [In a nilpotent p-group the maximal subgroups are the subgroups of index p](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1049 "IsPGroup.isCoatom_iff_index_eq_prime")
