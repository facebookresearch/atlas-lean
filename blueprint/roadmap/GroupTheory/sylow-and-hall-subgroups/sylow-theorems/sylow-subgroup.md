# Sylow p-subgroup: a maximal p-subgroup

Let $p$ be a natural number and $G$ a group. A *Sylow $p$-subgroup* of $G$ is a subgroup $P$ that is a $p$-group, meaning that every element $g \in P$ satisfies $g^{p^k} = 1$ for some $k \ge 0$, and that is maximal with this property: every subgroup $Q$ of $G$ that is a $p$-group and contains $P$ equals $P$.

The definition makes no finiteness or primality assumption, and a Sylow $p$-subgroup is recorded as a subgroup together with this maximality. For a finite group $G$ and a prime $p$, write $|G| = p^a m$ with $p \nmid m$; then the Sylow $p$-subgroups in this sense are exactly the subgroups of order $p^a$, the usual textbook definition. That agreement is a consequence of the Sylow theorems and Lagrange's theorem, not part of the definition.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 5, introduction, p. 77 (Sylow $p$-subgroups of a finite group as the subgroups whose order is the highest power of $p$ dividing the group order).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Sylow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L54 "Sylow").
