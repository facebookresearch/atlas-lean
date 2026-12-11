# An ordered complex series in real coordinates

Suppose $z_n=x_n+iy_n$ for $n\ge1$, where both components are real, and let $X,Y\in\mathbb R$. The series with terms $z_n$ converges in its given order to $X+iY$ if and only if

$$
\sum_{n=1}^{\infty}x_n=X
\qquad\text{and}\qquad
\sum_{n=1}^{\infty}y_n=Y.
$$

All three sums are limits of the first $N$ terms as $N\to\infty$: for each positive tolerance, all sufficiently late partial sums must be within that tolerance of the stated value. No absolute convergence is required.

## Depends on

- [Tri Hex Plane Coordinates](../../../StatisticalMechanics/random-cluster-model/infinite-volume-random-cluster-measures/tri-hex/plane-positions-of-the-triangular-and-hexagonal/tri-hex-plane-coordinates.md): identifies a complex number with its real and imaginary coordinates.
- [Convergence of a series in order](../convergence/riemann-rearrangement-theorem/ordered-has-sum.md): the component series use their partial sums in the given order.

## Proof depends on

- [A complex sequence limit in real coordinates](a-complex-sequence-limit-in-real-coordinates.md): the real-linear coordinate identification gives $S_N=X_N+iY_N$ for the sums of the first $N$ terms; apply the sequence criterion to these partial sums.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 5, [“Series,” subsection “Convergence of series”](https://complex-analysis.com/content/series.html#section2), Theorem 2 and the decomposition of the partial sums in its proof.
