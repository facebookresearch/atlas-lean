# Excess degree distribution and generating functions

Let $(p_k)_{k \ge 0}$ be a probability distribution on $\mathbb{Z}_{\ge 0}$ with finite positive mean $\langle k \rangle = \sum_{k=1}^\infty k p_k \in (0, \infty)$. Following a uniformly random half-edge to its endpoint reaches a vertex of degree $k + 1$ with probability $q_k = (k + 1) p_{k+1} / \langle k \rangle$, defining the **excess degree distribution** $(q_k)_{k \ge 0}$.

## Definition

Let $(p_k)_{k \ge 0}$ satisfy $p_k \ge 0$, $\sum_{k=0}^\infty p_k = 1$, and $0 < \langle k \rangle = \sum_{k=1}^\infty k p_k < \infty$.

1. The **degree probability generating function** is

    $$
    G_0(z) = \sum_{k=0}^\infty p_k z^k \qquad (z \in [0, 1]),
    $$

    which satisfies $G_0(1) = 1$ and $G_0'(1^-) = \langle k \rangle$.

2. The **excess (remaining) degree distribution** $(q_k)_{k \ge 0}$ is the size-biased shifted distribution

    $$
    q_k = \frac{(k + 1)\, p_{k+1}}{\langle k \rangle} \qquad (k \in \mathbb{Z}_{\ge 0}),
    $$

    which sums to $1$ and gives the number of remaining half-edges at the endpoint of a uniformly random half-edge.

3. Its **excess-degree generating function** is

    $$
    G_1(z) = \sum_{k=0}^\infty q_k z^k = \frac{G_0'(z)}{\langle k \rangle} \qquad (z \in [0, 1]).
    $$

## Depends on

- [The friendship paradox](../friendship-paradox.md)

## Proof depends on

None.

## Expansion

Derived here, not stated by the cited sources: when the second moment $\langle k^2 \rangle = \sum_{k=0}^\infty k^2 p_k$ is finite, the mean excess degree equals

$$
\sum_{k=0}^\infty k q_k = G_1'(1^-) = \frac{\langle k^2 \rangle - \langle k \rangle}{\langle k \rangle} = \frac{\langle k(k - 1) \rangle}{\langle k \rangle},
$$

and when $\langle k^2 \rangle = \infty$ this sum diverges to $+\infty$.

## Sources

- M. E. J. Newman, S. H. Strogatz, and D. J. Watts, ["Random graphs with arbitrary degree distributions and their applications"](https://doi.org/10.1103/PhysRevE.64.026118), *Physical Review E* 64 (2001), 026118, Section II, Equations (1)–(6).
- R. van der Hofstad, [*Random Graphs and Complex Networks, Volume 1*](https://doi.org/10.1017/9781316779422), Cambridge University Press, 2017, Section 7.2 (size-biased degree distribution).
