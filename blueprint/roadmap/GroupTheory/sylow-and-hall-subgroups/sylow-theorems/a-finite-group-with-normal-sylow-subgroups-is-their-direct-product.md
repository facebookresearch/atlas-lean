# A finite group whose Sylow subgroups are all normal is the direct product of them

Let $G$ be a finite group such that, for every prime $p$, every [Sylow $p$-subgroup](sylow-subgroup.md) of $G$ is normal. Then, for each prime $p$ dividing $|G|$, $G$ has exactly one Sylow $p$-subgroup $P_p$, and multiplying components gives an isomorphism of groups

$$
\prod_{p \mid |G|} P_p \;\longrightarrow\; G, \qquad (x_p)_p \longmapsto \prod_p x_p,
$$

where the product runs over the prime divisors of $|G|$ (the elements of distinct $P_p$ commute, so the order of the factors does not matter). The construction indexes each factor by a prime divisor $p$ of $|G|$ and then by the Sylow $p$-subgroups of $G$, of which there is exactly one.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Corollary 5.9, p. 80.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Sylow.directProductOfNormal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L920 "Sylow.directProductOfNormal").
