# Sequential commutation orbits and diameter

For a tracial algebra $P$, a Haar unitary $u\in P$ satisfies $\tau(u^k)=0$ for each nonzero integer $k$. Write $\mathcal H(P)$ for its Haar unitaries. For Haar unitaries $u,v\in P$, a sequential commutation chain in $P$ is a finite chain of Haar unitaries from $u$ to $v$ whose adjacent members commute. The published treatment is Kunnawalkam Elayavalli and Patchell, Section 2.1 and Definition 3.1 of the cited author manuscript.

In the survey's orbit questions, $u,v\in\mathcal H(N)$ are viewed diagonally in $N^{\mathcal U}$, and the intervening unitaries may lie in $N^{\mathcal U}$. Define $u\sim_{N^{\mathcal U}}v$ by existence of such a chain. The sequential commutation orbits in $N$ are the equivalence classes of this relation on $\mathcal H(N)$. In Problem 27 the ambient algebra for the chain is explicitly $M^{\mathcal U}$, including its endpoint $v_i$; it is not replaced by another ultrapower.

The path length counts commuting steps, following Definition 3.11 of that manuscript: distinct commuting endpoints have length one, and a chain with one intervening unitary has length at most two. When there is one orbit, write $p_N(u,v)$ for the shortest such length in the ultrapower. Preserving the survey's notation, its diameter is

$$\mathfrak O(N)=\sup_{u,v\in\mathcal H(N)}p_N(u,v).$$

**Notation clash.** The survey uses $\mathfrak O$ for diameter, while Definition 6.1 of Kunnawalkam Elayavalli and Patchell uses $\mathfrak R$ for diameter and $\mathfrak O$ for the number of orbits. Here $\mathfrak O(N)$ always means the survey's diameter, not that paper's orbit count. The source also writes $\mathfrak O(M)$ while using $N$ in its definition; the notation here consistently uses $N$. The unbound integer in Problem 23 remains a separate quantifier question.

## Depends on

- [Tracial-ultraproduct conventions](tracial-ultraproduct-conventions.md)
- [Haar unitaries](haar-unitaries.md)
- [Sequential commutation relation](sequential-commutation-relation.md)
- [Sequential commutation path length](sequential-commutation-path-length.md)
- [Sequential commutation diameter and orbit count](sequential-commutation-diameter-and-orbit-count.md)

## Proof depends on

No solution to a question is assumed by these definitions.


## Sources

- [Elayavalli, survey v3, sequential-commutation section](https://arxiv.org/abs/2511.20377v3).
- [Kunnawalkam Elayavalli and Patchell, Sequential commutation in tracial von Neumann algebras, Journal of Functional Analysis 288 (2025), 110719](https://doi.org/10.1016/j.jfa.2024.110719).
- [Version read: arXiv:2311.06392v4, Section 2.1 and Definitions 3.1, 3.11 and 6.1; numbering refers to this edition](https://arxiv.org/abs/2311.06392v4).
