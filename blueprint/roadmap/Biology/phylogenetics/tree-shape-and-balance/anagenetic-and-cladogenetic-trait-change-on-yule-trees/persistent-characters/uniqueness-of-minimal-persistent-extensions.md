# Uniqueness of minimal persistent extensions

This page concerns the assignments of states to the vertices of a rooted binary phylogenetic tree that realize a persistent binary character with the fewest changes, and asks how many such assignments a persistent character has.

**Setting.** Let $T$ be a rooted binary phylogenetic tree on $X=\{1,\dots,n\}$ with root $\rho$, augmented by a *root edge* $\rho'\rho$ whose extra endpoint $\rho'$ has state $0$. A binary character $f:X\to\{0,1\}$ is *persistent* on $T$ if some assignment of states to all vertices extending $f$ uses at most one $0\to1$ change followed by at most one $1\to0$ change (edges directed away from $\rho'$). An *extension* of $f$ is an assignment $g$ of states to all vertices, with $g(\rho')=0$, that agrees with $f$ on $X$. Its *changing number* $ch(g)$ is the number of edges, the root edge included, whose two endpoints get different states. An extension is *persistent* if it uses at most one $0\to1$ change followed by at most one $1\to0$ change. A *minimal persistent extension* of a persistent character $f$ is a persistent extension of $f$ that minimizes $ch(g)$.

**Proposition.** Each persistent character has a unique minimal persistent extension.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*, arXiv:1802.02520 (2018). <https://doi.org/10.48550/arXiv.1802.02520> Proposition 1. Published version: Advances in Applied Mathematics 119 (2020) 102046, <https://doi.org/10.1016/j.aam.2020.102046>.
