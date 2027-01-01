# Parent choice in the finite mutation ratchet

Fix an integer $N\ge 1$ and a real selection coefficient $0\le s<1$.
Label the individuals by $I=\{1,\ldots,N\}$ and write $k_j$ for the
nonnegative integer mutation load of individual $j$. Given the current
load vector $k$, the probability that a child chooses parent $j$ is

$$p_s(k,j)=\frac{(1-s)^{k_j}}{\sum_{r\in I}(1-s)^{k_r}}.$$

The weights are positive. The neutral case $s=0$ gives equal weight to
every parent.

## Depends on

- [Multiplicative fitness](fitness.md)

## Proof depends on

This definition has no proof prerequisites.

## Sources

- J. Audiffren and E. Pardoux, [*Muller's ratchet clicks in finite time*](https://arxiv.org/abs/1303.2037v1), *Stochastic Processes and their Applications* 123 (2013), 2370–2397, §1, p. 2 of arXiv:1303.2037v1: parent probability in the discrete model, with $s$ denoted by $\alpha$. The denominator there groups the parents by load. The range here excludes $\alpha=1$ so the weights are defined and positive for every load vector.
