# Number of labeled histories of a fixed topology

This page counts the labeled histories, without simultaneous events, of one fixed at-most-$r$-furcating labeled topology. It expresses the count through the numbers of internal nodes in the subtrees of the topology.

**Setting.** A rooted leaf-labeled tree is *at-most-$r$-furcating* if every internal node has between $2$ and $r$ children. The labeled topologies considered here are at-most-$r$-furcating. A *labeled history* of a labeled topology $T$ is a linear ordering of its internal nodes compatible with ancestry, that is, a linear extension of the poset of internal nodes ordered by descent (without simultaneity). Equivalently, it is a bijection $f$ from the internal nodes of $T$ to $\{1, \dots, w(T)\}$ such that $f(u) < f(v)$ whenever $u \neq v$ and $u$ is descended from $v$. Here $w(T)$ is the number of internal nodes of $T$, the root included, and $N(T)$ is the number of labeled histories of $T$.

**Proposition.** Without simultaneous events, a fixed labeled topology $T$ with $n \ge 2$ leaves has

$$N(T) = \frac{w(T)!}{\prod_{v \in V^0(T)} w(v)}$$

labeled histories, where $V^0(T)$ is the set of internal nodes and $w(v)$ is the number of internal nodes in the subtree rooted at $v$ (including $v$).

## Depends on

- [Linear extensions of a finite poset](../../../../Combinatorics/partially-ordered-sets/linear-extensions-of-posets/linear-extensions.md)

## Proof depends on

- [Linear extensions of a finite poset](../../../../Combinatorics/partially-ordered-sets/linear-extensions-of-posets/linear-extensions.md)

## Proof idea

For a fixed topology, a labeled history is a linear extension of the internal-node poset, which is a rooted forest. The hook-length formula for forests gives $N(T)$, independent of the furcation degrees.

## Sources

- E. H. Dickey and N. A. Rosenberg, "Labeled histories and maximally probable labeled topologies with multifurcation", Discrete Applied Mathematics 391 (2026), 192–203, <https://doi.org/10.1016/j.dam.2026.04.032>. Numbering as in the preprint arXiv:2511.16799v1, <https://arxiv.org/abs/2511.16799v1>: Proposition 2 (Section 3.1.2), credited there to Semple and Steel, p. 23.
