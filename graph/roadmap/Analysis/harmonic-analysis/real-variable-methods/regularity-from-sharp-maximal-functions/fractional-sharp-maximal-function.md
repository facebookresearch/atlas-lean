# Fractional sharp maximal function

Let $f$ be real and locally Lebesgue integrable on $\mathbb R^n$ and let $\beta>0$. For a Euclidean ball $B$, write $f_B=|B|^{-1}\int_B f(z)\,dz$. For $0<R\le\infty$, the fractional sharp maximal function with cutoff $R$ takes values in $[0,\infty]$ and is given by

$$
f^{\#}_{\beta,R}(x)=\sup_{0<r<R}\frac{1}{r^\beta |B(x,r)|}\int_{B(x,r)}|f(z)-f_{B(x,r)}|\,dz.
$$

Write $f^{\#}_\beta=f^{\#}_{\beta,\infty}$. The mean that is subtracted is the mean of $f$ on the same ball, not its value at the center.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md): use Euclidean distance and Lebesgue measure.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the averaging sets are open balls with a fixed center and varying positive radii.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): integrate the function to form its mean, then its absolute deviation from that mean.
- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): the supremum of the nonnegative oscillations is taken in the extended nonnegative reals.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.5, “Pointwise estimates”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=151), Department of Mathematics, Aalto University, 2026, Definition 5.47, printed p. 148.

## Related topics

- [John–Nirenberg inequality](../bounded-mean-oscillation/exists-volume-abs-sub-average-gt-le.md): ordinary unscaled mean oscillation on intervals occurs in the BMO estimate; the fractional sharp function has a positive scale exponent.
