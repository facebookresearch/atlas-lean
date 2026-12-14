# Fagin and Beeri-Dowd-Fagin-Statman: Armstrong relations for functional dependencies

Every set of functional dependencies has an Armstrong relation, which satisfies exactly the dependencies it implies, and the minimum size of such a relation is governed by the meet-irreducible closed attribute sets, so it can be exponential in the number of attributes.

**Theorem (Fagin, 1982; Beeri, Dowd, Fagin and Statman, 1984).** Let $\Sigma$ be a set of functional dependencies over a nonempty finite attribute set $U$, with every attribute ranging over an infinite domain. A set $X \subseteq U$ is *closed* if $X = X^+$, its closure under $\Sigma$; the closed sets form a family closed under intersection with top element $U$ (the empty intersection). Let $\mathrm{GEN}(\Sigma)$ be the family of closed sets $X \ne U$ that are not the intersection of closed sets properly containing $X$. For a relation $r$, the *agree set* of two distinct tuples $t \ne t'$ of $r$ is $\{A \in U : t[A] = t'[A]\}$. An *Armstrong relation* for $\Sigma$ is a finite nonempty relation $r$ over $U$ such that for every functional dependency $\sigma$ over $U$, $r$ satisfies $\sigma$ iff $\Sigma$ implies $\sigma$.

1. Every $\Sigma$ has an Armstrong relation; a nonempty relation $r$ is an Armstrong relation for $\Sigma$ iff every agree set of $r$ is closed and every member of $\mathrm{GEN}(\Sigma)$ is an agree set of $r$.
2. If $s \ge 1$ is the minimum number of tuples of an Armstrong relation for $\Sigma$, then

$$
\binom{s}{2} \ge \lvert \mathrm{GEN}(\Sigma) \rvert \quad \text{and} \quad s \le \lvert \mathrm{GEN}(\Sigma) \rvert + 1 .
$$

3. For $U = \{A_1, B_1, \dots, A_n, B_n, C\}$ and $\Sigma = \{\{A_i, B_i\} \to C : 1 \le i \le n\}$, $\lvert \mathrm{GEN}(\Sigma) \rvert \ge 2^n$, so $s \ge 2^{n/2}$.

## Expansion

A relation satisfies $X \to A$ iff every agree set containing $X$ contains $A$. If all agree sets are closed and $\Sigma$ does not imply $X \to A$, then $X^+$ is an intersection of members of $\mathrm{GEN}(\Sigma)$ (it is not $U$, since $A \notin X^+$), so some member $G \supseteq X$ with $A \notin G$ is an agree set, and $r$ violates $X \to A$; conversely an Armstrong relation's agree sets are closed (each satisfies the implied dependencies) and each $G \in \mathrm{GEN}(\Sigma)$ must be an agree set, since otherwise the dependency $G \to (G' \setminus G)$, with $G'$ the intersection of the closed agree-set supersets of $G$, would hold. A one-tuple relation has no agree sets and is Armstrong exactly when $\mathrm{GEN}(\Sigma)$ is empty. For the upper bound, take a base tuple $t_0$ and, for each $G \in \mathrm{GEN}(\Sigma)$, a tuple $t_G$ equal to $t_0$ on $G$ and with fresh values elsewhere; its agree sets are the sets $G$ and the intersections $G \cap G'$, all closed. The lower bound counts pairs of distinct tuples. For item 3, a set choosing exactly one of $A_i, B_i$ for every $i$ is closed, and every closed proper superset contains both $A_i$ and $B_i$ for some $i$ or contains $C$, hence contains $C$, so the set is not the intersection of its closed proper supersets; there are $2^n$ such sets.

Key unstated prerequisites needed before this node is ready for formalization:

- Closure of attribute sets under functional dependencies and the lattice of closed sets.
- Agree sets of pairs of tuples and the characterization of Armstrong relations by agree sets.
- Closure of functional dependency satisfaction under direct products of relations.

## Depends on

- [Armstrong's theorem](derives-iff-entails.md)
- [Entailment of functional dependencies](entails.md)

## Proof depends on

- [Armstrong's theorem](derives-iff-entails.md)
- [Entailment of functional dependencies](entails.md)

## Sources

- R. Fagin, "Horn clauses and database dependencies", Journal of the ACM 29(4) (1982), pp. 952–985, [doi:10.1145/322344.322347](https://doi.org/10.1145/322344.322347) (existence of Armstrong relations for faithful dependencies, including functional dependencies).
- C. Beeri, M. Dowd, R. Fagin and R. Statman, "On the structure of Armstrong relations for functional dependencies", Journal of the ACM 31(1) (1984), pp. 30–46, [doi:10.1145/2422.322414](https://doi.org/10.1145/2422.322414) (bounds on the size of minimum Armstrong relations in terms of the generators of the closed sets).
