# Mixed payoff certificates from an interior monocyclic rest point

Let $A=(a_{ij})$ be a real $n\times n$ matrix with $n\ge2$ and indices taken
modulo $n$. Assume $A$ is monocyclic: each diagonal entry is zero, each
$a_{j+1,j}$ is strictly positive and all remaining entries are nonpositive.

Let $S_n=\{x\in\mathbb R^n:x_i\ge0,\ \sum_i x_i=1\}$ and suppose $z\in S_n$
is a rest point of the replicator equation in the relative interior. Thus
$z_i>0$ and $z_i((Az)_i-z^{\mathsf T}Az)=0$ for every $i$. Write
$v=z^{\mathsf T}Az$ for its mean payoff. A mixed row strategy $p\in S_n$
earns $(p^{\mathsf T}A)_j=\sum_i p_i a_{ij}$ against pure column $j$.

- If $v>0$, there is a $p\in S_n$ with $p_i>0$ for every $i$ and
  $(p^{\mathsf T}A)_j>0$ for every $j$.
- If $v\le0$, there is a $p\in S_n$ with $(p^{\mathsf T}A)_j\le0$ for every
  $j$. This includes $v=0$ and does not require all $p_i$ to be positive.

In each case one strategy must satisfy the inequalities in all columns.

## Depends on

- [Probability simplex](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/the-standard-simplex/nonnegative-coordinates-with-unit-sum.md) and [its relative interior](../../../GameTheory/noncooperative-games/evolutionary-dynamics-and-revision-protocols/simplex-interior.md)
- [Mean fitness](mean-fitness.md) and [rest point of the replicator equation](is-rest-point.md)

## Proof depends on

- [Rest points in the interior are equalizers](is-rest-point-iff.md)
- [Attainment of the maximum on a nonempty finite set](../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/exists-max-image.md), also for the negatives of the ratios
- [Von Neumann's minimax theorem](../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/matrix-game-minimax.md) and [attainment at a saddle point](../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/matrix-game-exists-is-saddle-point-on.md)
- [Pairing a pure strategy with a payoff vector](../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/pure-best-responses-in-finite-zero-sum-matrix-ga/single-weights-dot-product.md)

## Expansion

For a mixed column $y$, compare the payoffs in the rows following a maximum
and a minimum of $y_i/z_i$. Allow a zero minimum.

## Sources

Both payoff certificates are derived here.

- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, <https://doi.org/10.1090/S0273-0979-03-00988-1>, Theorem 6 (not read; unverified), for monocyclic matrices.
