# A finite group whose Sylow subgroups are all normal is the direct product of them

Let $G$ be a finite group such that, for every prime $p$, every [Sylow $p$-subgroup](sylow-subgroup.md) of $G$ is normal. For each prime $p$ dividing $|G|$, let $P_p$ be a Sylow $p$-subgroup of $G$. Then multiplying components gives an isomorphism of groups

$$
\prod_{p \mid |G|} P_p \;\longrightarrow\; G, \qquad (x_p)_p \longmapsto \prod_p x_p,
$$

where the product runs over the prime divisors of $|G|$. The construction indexes each factor by a prime divisor $p$ of $|G|$ and then by the Sylow $p$-subgroups of $G$.

**Background (not part of the linked statement).** By `Sylow.unique_of_normal`, for each prime $p$ dividing $|G|$, $G$ has exactly one Sylow $p$-subgroup $P_p$. Elements of distinct $P_p$ commute, since the $P_p$ are normal and meet trivially (Milne, proof of Corollary 5.9), so the order of the factors in the product above does not matter.

## Sources

- At the Mathlib revision below, uniqueness of a normal Sylow subgroup is `Sylow.unique_of_normal` in `Mathlib.GroupTheory.Sylow`. Commutation of distinct factors follows from `Subgroup.commute_of_normal_of_disjoint` in `Mathlib.Algebra.Group.Subgroup.Basic` and `IsPGroup.disjoint_of_ne` in `Mathlib.GroupTheory.PGroup`.
- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Corollary 5.9, p. 80.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Sylow.directProductOfNormal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L920 "Sylow.directProductOfNormal").
