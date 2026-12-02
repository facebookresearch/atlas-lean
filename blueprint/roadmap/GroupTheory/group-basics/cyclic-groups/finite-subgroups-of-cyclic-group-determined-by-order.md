# Finite subgroups of a cyclic group are determined by their orders

Let $G$ be a [cyclic group](cyclic-group.md) and let $H$ and $K$ be finite subgroups of $G$. Then $H = K$ if and only if $|H| = |K|$. More precisely, $H \subseteq K$ if and only if $|H|$ divides $|K|$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsCyclic.subgroup_eq_iff_card_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L1006 "IsCyclic.subgroup_eq_iff_card_eq"), in `Mathlib.GroupTheory.SpecificGroups.Cyclic`.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the inclusion criterion: [`IsCyclic.subgroup_le_iff_card_dvd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L985 "IsCyclic.subgroup_le_iff_card_dvd"), in `Mathlib.GroupTheory.SpecificGroups.Cyclic`.
