# Entire extension of the cosine deficit quotient

Let $F(z)=(1-\cos z)/z^2$ at nonzero complex $z$, where $\cos z=(e^{iz}+e^{-iz})/2$. The singularity at the origin is removable: assigning $F(0)=1/2$ makes $F$ entire. The extension is given on all of $\mathbb C$ by

$$
F(z)=\sum_{n=0}^{\infty}\frac{(-1)^n z^{2n}}{(2n+2)!}.
$$

## Depends on

- [Isolated singularity, removable singularity, pole and essential singularity](../isolated-singularity-and-its-types.md)
- [Entire functions](../../../../entire-functions/growth-of-entire-functions-along-continua/entire.md): the extension is holomorphic on the whole complex plane.

## Proof depends on

- [Double pole of cosine divided by the square](double-pole-of-cosine-divided-by-the-square.md): subtract the displayed series for the cosine quotient from the reciprocal square; their negative-power terms cancel.
- [A dominated series of holomorphic functions is holomorphic](../../../holomorphic-sum-of-dominated-series.md): the remaining power series converges normally on each bounded disc by its factorial denominators, hence defines a holomorphic sum.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 5, [“Classification of Singularities,” subsection “Removable singularity”](https://complex-analysis.com/content/classification_of_singularities.html#section3), first worked quotient after Figures 4–6, the series and the sentence assigning its value at zero, before Exercise 1.

## Related topics

- [The second-order divided difference of a holomorphic function is holomorphic](../differentiable-on-dslope-dslope.md): the general holomorphic extension of a second divided difference, rather than these explicit coefficients.
