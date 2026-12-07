# A unique Sylow p-subgroup is normal

Let $G$ be a group and $p$ a natural number such that $G$ has at most one [Sylow $p$-subgroup](sylow-subgroup.md), and let $P$ be a Sylow $p$-subgroup of $G$. Then $P$ is a normal subgroup of $G$. No finiteness or primality assumption is needed: every conjugate of $P$ is again a Sylow $p$-subgroup, hence equal to $P$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Corollary 5.8, p. 80 (the direction "only Sylow $p$-subgroup implies normal", for finite $G$ and prime $p$; the general form follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Sylow.normal_of_subsingleton`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L878 "Sylow.normal_of_subsingleton").
