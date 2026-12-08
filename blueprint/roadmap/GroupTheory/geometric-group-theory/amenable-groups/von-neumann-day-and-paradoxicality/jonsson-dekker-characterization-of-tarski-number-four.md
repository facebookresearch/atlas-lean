# Jónsson-Dekker characterization of Tarski number four

Every group $G$ satisfies $T(G) \ge 4$, and $T(G) = 4$ holds if and only if $G$ contains a non-abelian free subgroup isomorphic to $F_2$.

**Theorem (Jónsson; Dekker).** Let $G$ be a group.

1. $T(G) \ge 4$.
2. $T(G) = 4$ if and only if $G$ contains a subgroup isomorphic to the free group $F_2$ of rank $2$.

**Proof outline.** In any paradoxical decomposition $G = \bigcup_{i=1}^m P_i g_i = \bigcup_{j=1}^n Q_j h_j$ with pairwise disjoint pieces, $m = 1$ would give $P_1 g_1 = G$ hence $P_1 = G$ and all $Q_j = \emptyset$, impossible; similarly $n \ge 2$, so $T(G) = m + n \ge 4$. If $F_2 = \langle a, b \rangle \le G$, choosing a transversal for the left cosets of $F_2$ in $G$ lifts the standard $4$-piece paradoxical decomposition of $F_2$ into four pieces covering $G$ twice, giving $T(G) = 4$. Conversely, if $T(G) = 4$, after right-multiplying the translating sets one may assume $S_1 = \{1, g\}$ and $S_2 = \{1, h\}$ with $G = P_1 \sqcup P_2 g = Q_1 \sqcup Q_2 h$ and $P_1, P_2, Q_1, Q_2$ pairwise disjoint; ping-pong on the four disjoint subsets $P_1, P_2, Q_1, Q_2$ under $g$ and $h$ forces $g$ and $h$ to generate a free subgroup of rank $2$.

## Depends on

- [k-paradoxical decomposition and the Tarski number of a group](k-paradoxical-decomposition-and-tarski-number.md)
- [Free group](../../../free-groups/free-group.md)
- [Subgroup](../../../group-basics/subgroup.md)

## Proof depends on

- [k-paradoxical decomposition and the Tarski number of a group](k-paradoxical-decomposition-and-tarski-number.md)
- [Free group](../../../free-groups/free-group.md)

## Sources

- Mark V. Sapir, *Combinatorial Algebra: Syntax and Semantics*, Springer Monographs in Mathematics, Springer (2014), [DOI 10.1007/978-3-319-08031-4](https://doi.org/10.1007/978-3-319-08031-4), Theorem 5.8.38.
- Stan Wagon, *The Banach–Tarski Paradox*, Cambridge University Press (1993), [DOI 10.1017/CBO9780511609596](https://doi.org/10.1017/CBO9780511609596), Chapter 4, Theorem 4.5.
- Mikhail Ershov, Gili Golan, and Mark Sapir, *The Tarski numbers of groups*, Adv. Math. 284 (2015), 21–53, [DOI 10.1016/j.aim.2015.07.010](https://doi.org/10.1016/j.aim.2015.07.010); [arXiv:1401.2202v4](https://arxiv.org/abs/1401.2202v4), Section 1, p. 1.
