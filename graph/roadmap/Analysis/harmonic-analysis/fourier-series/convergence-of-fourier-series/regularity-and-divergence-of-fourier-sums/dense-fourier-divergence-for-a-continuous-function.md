# Dense Fourier divergence for a continuous function

There exist a continuous function $f:[-\pi,\pi]\to\mathbb C$ and a countable dense subset $D$ of $[-\pi,\pi]$ such that, for each $x\in D$, the sequence of symmetric Fourier sums $S_N f(x)$ has no limit in $\mathbb C$. Here density means that $D$ meets every nonempty relatively open subinterval. The sums and their coefficients are

$$
\widehat f(k)=\frac{1}{2\pi}\int_{-\pi}^{\pi} f(t)e^{-ikt}\,dt,
\qquad S_N f(x)=\sum_{k=-N}^{N}\widehat f(k)e^{ikx}.
$$

## Depends on

- [Symmetric Fourier partial sums](../fourier-partial-sum.md): for this interval convention, periodize the restriction to $[-\pi,\pi)$ to compute the coefficients. Changing a value at an endpoint does not affect the integral, and the trigonometric partial sums themselves have the same value at $-\pi$ and $\pi$.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Countable subsets of a set](../../../../../SetTheory/infinitary-combinatorics/clubs-stationary-sets-and-normal-ideals/countable-subsets-of-a-set.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Expansion

Attach a construction of a continuous function with divergence on a countable dense set as stated in Kinnunen, §2.10, Remark 2.51(2), p. 36.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§2.10, Remark 2.51(2), p. 36](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=39) (existence, stated without a construction); [§2.3, Definition 2.18, p. 15](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=18) (sums).

## Related topics

- [Carleson's theorem](../carleson-ae-tendsto.md)
