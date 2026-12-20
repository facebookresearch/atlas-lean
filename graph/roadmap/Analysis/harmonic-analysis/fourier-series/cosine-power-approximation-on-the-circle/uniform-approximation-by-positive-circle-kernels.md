# Uniform approximation by positive circle kernels

Let $(K_n)$ be a positive approximate identity on the circle of length $2\pi$, and let $f:\mathbb T\to\mathbb C$ be continuous. Its convolutions with these kernels approximate it uniformly:

$$
\lim_{n\to\infty}\sup_{x\in\mathbb T}\left|\int_{-\pi}^{\pi} K_n(y)f(x-y)\,dy-f(x)\right|=0.
$$

## Depends on

- [Positive approximate identity on the circle](positive-approximate-identity-on-the-circle.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Expansion

Attach uniform continuity on the compact circle and the near/far integral estimate from (7.6) in the proof of Theorem 7.2, pp. 151–152.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 7](https://www.math.ucdavis.edu/~hunter/book/ch7.pdf#page=4), World Scientific, §7.1, Theorem 7.2, pp. 151–152, (7.6) and the split of the error into a neighborhood of zero and its complement.

## Related topics

- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)
