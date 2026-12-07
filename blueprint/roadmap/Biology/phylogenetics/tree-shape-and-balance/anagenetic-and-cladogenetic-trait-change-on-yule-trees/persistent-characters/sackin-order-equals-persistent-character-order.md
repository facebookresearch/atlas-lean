# Sackin order equals persistent-character order

This page compares two rooted binary phylogenetic trees with the same number of leaves. It asks whether ordering them by the Sackin index, a measure of tree balance, agrees with ordering them by their numbers of persistent characters.

**Setting.** Let $T$ be a rooted binary phylogenetic tree on $X=\{1,\dots,n\}$ with root $\rho$, augmented by a *root edge* $\rho'\rho$ whose extra endpoint $\rho'$ has state $0$. A binary character $f:X\to\{0,1\}$ is *persistent* on $T$ if some assignment of states to all vertices extending $f$ uses at most one $0\to1$ change followed by at most one $1\to0$ change (edges directed away from $\rho'$). The *Sackin index* is $\mathcal S(T)=\sum_{u\ \text{inner}} n_u$, where $n_u$ is the number of leaves below the inner vertex $u$ (root included). Let $\mathcal P(T)$ be the number of binary characters that are persistent on $T$. If $\mathcal S(T_1)<\mathcal S(T_2)$, then $T_1$ is called more balanced than $T_2$, and $T_2$ more imbalanced than $T_1$.

**Theorem.** Let $T_1$ and $T_2$ be rooted binary phylogenetic trees on $X$. Then, among rooted binary trees with $n$ leaves, $\mathcal S(T_1)<\mathcal S(T_2)$ if and only if $\mathcal P(T_1)<\mathcal P(T_2)$: the more imbalanced the tree, the more persistent characters.

## Depends on

None.

## Proof depends on

- [Persistent character counts via the Sackin index](persistent-character-counts-via-the-sackin-index.md)

## Sources

- K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*, arXiv:1802.02520 (2018). <https://doi.org/10.48550/arXiv.1802.02520> Corollary 2. Published version: Advances in Applied Mathematics 119 (2020) 102046, <https://doi.org/10.1016/j.aam.2020.102046>.
