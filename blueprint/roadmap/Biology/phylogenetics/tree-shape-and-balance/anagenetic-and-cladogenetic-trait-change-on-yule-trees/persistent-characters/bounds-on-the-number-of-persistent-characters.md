# Bounds on the number of persistent characters

This page asks how small and how large the number of persistent binary characters of a rooted binary phylogenetic tree can be when only the number of leaves of the tree is fixed.

**Setting.** Let $T$ be a rooted binary phylogenetic tree on $X=\{1,\dots,n\}$ with root $\rho$, augmented by a *root edge* $\rho'\rho$ whose extra endpoint $\rho'$ has state $0$. A binary character $f:X\to\{0,1\}$ is *persistent* on $T$ if some assignment of states to all vertices extending $f$ uses at most one $0\to1$ change followed by at most one $1\to0$ change (edges directed away from $\rho'$). Let $\mathcal P(T)$ be the number of binary characters that are persistent on $T$. For a real number $x$, $\lceil x\rceil$ is the least integer that is not smaller than $x$.

**Proposition.** For every rooted binary phylogenetic tree $T$ with $n\ge 2$ leaves, $2n\lceil\log_2 n\rceil-2^{\lceil\log_2 n\rceil+1}+4 \le \mathcal P(T)\le n^2-n+2$.

## Depends on

None.

## Proof depends on

- [Persistent character counts via the Sackin index](persistent-character-counts-via-the-sackin-index.md)
- [Persistent-character count of the caterpillar](persistent-character-count-of-the-caterpillar.md)

## Expansion

The lower bound is the minimum Sackin index for $n$ leaves.

## Sources

- K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*, arXiv:1802.02520 (2018). <https://doi.org/10.48550/arXiv.1802.02520> Proposition 2. Published version: Advances in Applied Mathematics 119 (2020) 102046, <https://doi.org/10.1016/j.aam.2020.102046>.
