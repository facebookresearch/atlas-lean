# A bounded approximating sequence from separable BAP

For $\lambda\ge1$, a separable $\mathbb K$-Banach space $E$ with $\lambda$-BAP, $\mathbb K=\mathbb R$ or $\mathbb C$, admits finite-rank $U_n:E\to E$ with $\|U_n\|\le\lambda$ and $U_n\to I$ uniformly on every compact subset.

## Proof sketch

Choose a countable dense sequence $(x_j)$. Apply BAP to its first $n$ points with error $1/n$. Given $x$, choose a nearby dense point $y$, then use $\|U_nx-x\|\le(\lambda+1)\|x-y\|+\|U_ny-y\|$. The compact finite-net argument gives uniform convergence. This is the fixed-constant direction of the [separable BAP sequence criterion](../../separable-bap-sequence-criterion.md).

## Depends on

- [The lambda-bounded approximation property](../../lambda-bounded-approximation-property.md)

## Proof depends on

- [Bounded pointwise convergence is uniform on compact sets](../../bounded-pointwise-compact-uniform-convergence.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), Theorem 1.2 proof, printed p. 4.
