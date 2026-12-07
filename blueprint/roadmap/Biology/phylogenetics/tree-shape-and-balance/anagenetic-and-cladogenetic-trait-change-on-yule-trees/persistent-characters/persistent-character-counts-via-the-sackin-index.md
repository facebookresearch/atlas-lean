# Persistent character counts via the Sackin index

This page counts the binary characters that are persistent on a rooted binary phylogenetic tree, both those of parsimony score two and all of them, and expresses these counts through the Sackin index of the tree.

**Setting.** Let $T$ be a rooted binary phylogenetic tree on $X=\{1,\dots,n\}$ with root $\rho$, augmented by a *root edge* $\rho'\rho$ whose extra endpoint $\rho'$ has state $0$. A binary character $f:X\to\{0,1\}$ is *persistent* on $T$ if some assignment of states to all vertices extending $f$ uses at most one $0\to1$ change followed by at most one $1\to0$ change (edges directed away from $\rho'$). Let $l(f,T)$ be the Fitch parsimony score of $f$ on $T$ (root edge ignored), that is, the least number of edges of $T$ whose endpoints get different states, over all assignments of states to the vertices that agree with $f$ on the leaves. The *Sackin index* is $\mathcal S(T)=\sum_{u\ \text{inner}} n_u$, where $n_u$ is the number of leaves below the inner vertex $u$ (root included). Let $\mathcal P_2(T)$ be the number of binary characters $f$ with $l(f,T)=2$ that are persistent on $T$, and let $\mathcal P(T)$ be the number of all binary characters that are persistent on $T$.

In the first phase of the Fitch algorithm, each leaf $i$ gets the set $\{f(i)\}$, and each inner vertex whose children have sets $A$ and $B$ gets $A\cap B$ if this set is non-empty and $A\cup B$ otherwise. A vertex that gets $\{0,1\}$ as the union of $\{0\}$ and $\{1\}$ is a *Fitch union vertex*.

**Theorem.** For $n\ge 2$, the number of persistent characters of parsimony score $2$ and the total number of persistent characters are $\mathcal P_2(T)=2\,\mathcal S(T)-6n+8$ and $\mathcal P(T)=2\,\mathcal S(T)-2n+4$.

## Depends on

- [Fitch's algorithm computes the small-parsimony score](../../../likelihood-and-parsimony/small-parsimony-problem/fitch-score-eq.md)

## Proof depends on

- [Fitch characterization of persistent characters](fitch-characterization-of-persistent-characters.md)
- [Uniqueness of minimal persistent extensions](uniqueness-of-minimal-persistent-extensions.md)

## Expansion

All $4n-4$ characters of score at most $1$ (the two constants and both colorings of each of the $2n-3$ edge splits of the unrooted tree, each realizable with a possible extra change on the root edge) are persistent. A persistent character of score $2$ is determined by its pair of Fitch union vertices: for every inner $u$ that is a non-adjacent ancestor of an inner $w$ there are exactly two such characters (the two pending subtrees of $w$ can swap states). An inner vertex $u$ has $n_u-2$ inner proper descendants, so there are $\sum_u (n_u-2)=\mathcal S(T)-2n+2$ ancestor pairs of inner vertices, of which $n-2$ are adjacent; this leaves $\mathcal S(T)-3n+4$ admissible pairs, and doubling and adding the $4n-4$ score-$\le1$ characters yields the formulas.

## Sources

- K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*, arXiv:1802.02520 (2018). <https://doi.org/10.48550/arXiv.1802.02520> Theorem 2. Published version: Advances in Applied Mathematics 119 (2020) 102046, <https://doi.org/10.1016/j.aam.2020.102046>.
