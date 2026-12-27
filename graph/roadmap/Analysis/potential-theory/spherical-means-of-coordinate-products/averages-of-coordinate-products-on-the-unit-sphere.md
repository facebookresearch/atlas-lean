# Averages of coordinate products on the unit sphere

Let $d\ge 2$, and give the Euclidean unit sphere $S^{d-1}\subset\mathbb R^d$ its surface measure normalized to total mass one, denoted by $\mu$. For any two coordinate indices $1\le i,j\le d$, the mean of the product of the corresponding coordinates is

$$
\int_{S^{d-1}} x_i x_j\,d\mu(x)=
\begin{cases}
1/d,& i=j,\\
0,& i\ne j.
\end{cases}
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Unit sphere](../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): here normalized by the area of the unit sphere.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): for the finite average over coordinate sign changes.
- [Sign averaging preserves the spherical outer-product mean](sign-averaging-preserves-the-spherical-outer-product-mean.md)
- [Coordinate sign average of an outer product](coordinate-sign-average-of-an-outer-product.md)
- [Normalized cylindrical integral for a coordinate square](normalized-cylindrical-integral-for-a-coordinate-square.md)

## Expansion


Use sign-average invariance and the finite outer-product average to cancel the mixed entries (§4.4, proof of Proposition 15, p. 15). For the diagonal entries, derive the cylindrical surface-measure factor that reduces the spherical mean to the recorded one-variable integral, and justify the displayed evaluation (§3, proof of Proposition 9, p. 8).

## Sources

- J. Cantarella, K. Chapman, P. Reiter and C. Shonkwiler, [*Open and closed random walks with fixed edgelengths in $\mathbb R^d$*](https://www.math.colostate.edu/~clayton/research/papers/closure.pdf#page=8), author version dated 4 June 2018, *Journal of Physics A* **51** (2018), 434002. In §3 the proof of Proposition 9 computes the diagonal entries on p. 8, and the proof of Proposition 10 states the second-moment matrix on p. 9 just before (2). The [proof of Proposition 15, p. 15](https://www.math.colostate.edu/~clayton/research/papers/closure.pdf#page=15), calculates the off-diagonal cancellation and gives the same matrix identity.
