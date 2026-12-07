# Persistent-character count of the caterpillar

This page concerns the caterpillar, the rooted binary phylogenetic tree whose inner vertices all lie on one path from the root. It asks how many binary characters are persistent on this tree.

**Setting.** Let $T$ be a rooted binary phylogenetic tree on $X=\{1,\dots,n\}$ with root $\rho$, augmented by a *root edge* $\rho'\rho$ whose extra endpoint $\rho'$ has state $0$. A binary character $f:X\to\{0,1\}$ is *persistent* on $T$ if some assignment of states to all vertices extending $f$ uses at most one $0\to1$ change followed by at most one $1\to0$ change (edges directed away from $\rho'$). The *caterpillar* on $n$ leaves is the rooted binary tree whose inner vertices all lie on a single path that starts at the root, so that every inner vertex has at least one leaf as a child. As context, the source recalls from earlier work that the caterpillar is the unique tree with $n$ leaves of largest Sackin index, where the *Sackin index* is $\mathcal S(T)=\sum_{u\ \text{inner}} n_u$ and $n_u$ is the number of leaves below the inner vertex $u$ (root included).

**Proposition.** For $n\ge 2$, the caterpillar on $n$ leaves has $n^2-n+2$ persistent characters.

## Depends on

None.

## Proof depends on

- [Persistent character counts via the Sackin index](persistent-character-counts-via-the-sackin-index.md)

## Sources

- K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*, arXiv:1802.02520 (2018). <https://doi.org/10.48550/arXiv.1802.02520> Example following Theorem 2 (Section 3). Published version: Advances in Applied Mathematics 119 (2020) 102046, <https://doi.org/10.1016/j.aam.2020.102046>.
