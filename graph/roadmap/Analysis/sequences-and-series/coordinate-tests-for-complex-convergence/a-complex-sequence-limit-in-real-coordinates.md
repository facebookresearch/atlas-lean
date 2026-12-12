# A complex sequence limit in real coordinates

Write $z_n=x_n+iy_n$ for a sequence of complex numbers indexed by $n=1,2,\ldots$, with $x_n,y_n$ real. For any real $X,Y$,

$$
z_n\to X+iY
\quad\Longleftrightarrow\quad
x_n\to X\quad\text{and}\quad y_n\to Y.
$$

Here convergence to a proposed limit means that for each $\varepsilon>0$ all terms past some index have distance less than $\varepsilon$ from that limit. Distance is the modulus of the difference for complex numbers and its absolute value for real numbers.

## Depends on

- [Tri Hex Plane Coordinates](../../../StatisticalMechanics/random-cluster-model/infinite-volume-random-cluster-measures/tri-hex/plane-positions-of-the-triangular-and-hexagonal/tri-hex-plane-coordinates.md): identifies a complex number with its real and imaginary coordinates.
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): neighborhoods of a proposed finite limit are tested by open balls.

## Proof depends on

- [Squared Euclidean distance in the plane](../../../Geometry/euclidean-geometry/circles-and-conics/lune-of-hippocrates/euclidean-dist-sq.md): for $w=p+iq$, complex modulus is Euclidean length, $|w|^2=p^2+q^2$, so both $|p|$ and $|q|$ are at most $|w|$.
- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md): the triangle inequality bounds the length of a difference by the sum of the two component errors.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 5, [“Series,” subsection “Convergence of sequences”](https://complex-analysis.com/content/series.html#section1), Theorem 1 and its proof.
