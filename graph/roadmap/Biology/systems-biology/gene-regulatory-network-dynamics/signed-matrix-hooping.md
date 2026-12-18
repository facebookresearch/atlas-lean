# Signed hooping of a matrix

Let $n\ge 1$ be an integer and let $A=(a_{ij})$ be a real $n\times n$ matrix. Its signed interaction graph $G(A)$ has vertices $1,\ldots,n$. For each $i,j$, it has one edge $j\to i$ when $a_{ij}\ne 0$, with sign $+1$ if $a_{ij}>0$ and $-1$ if $a_{ij}<0$; otherwise it has no such edge. In particular, a nonzero diagonal entry gives a loop. A circuit is a directed cycle of length at least one whose vertices are distinct except at closure, with cycles identified up to cyclic rotation. A circuit is positive when the product of its edge signs is $+1$. A hooping $H$ in $G(A)$ is a possibly empty collection of pairwise vertex-disjoint circuits. Its support is the union of their vertex sets, its edge set $E(H)$ is the union of their edge sets, and its sign is $\operatorname{sgn}(H)=(-1)^{p+1}$, where $p$ is the number of positive circuits in $H$.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Soulé, Graphic requirements for multistationarity, ComPlexUs 1 (2003), 123–133, arXiv:q-bio/0403033v1, Sections 1.1–1.2, equation (1).
