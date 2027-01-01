# Weighted transitions recover the backward path integral

For the path targets of the sequential Monte Carlo sampler fix $1\le k<n\le p$ and a measurable $g:E\to\mathbb R$ with $\pi_n(|g|)<\infty$, where $\pi_n(|g|)=\int_E |g(x)|\pi_n(x)\,dx$. Put $h(x_{1:n})=g(x_n)$. Then for $P_k$-almost every path $x_{1:k}$, the composed weighted transitions satisfy

$$
(D_{k+1:n}h)(x_{1:k})=
\frac{1}{\pi_k(x_k)}\int_{E^{n-k}}g(x_n)\pi_n(x_n)
\prod_{j=k}^{n-1} L_j(x_{j+1},x_j)\,dx_{k+1:n}.
$$

Here $dx_{k+1:n}$ is product reference measure in the last $n-k$ coordinates. The identity only uses points with $\pi_k(x_k)>0$.

## Depends on

- [Sequential Monte Carlo samplers](sequential-monte-carlo-samplers.md)
- [Recursive moment conditions for sequential Monte Carlo path tests](smc-path-test-classes.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Product σ-algebra of a family of measurable spaces](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Sources

- P. Del Moral, A. Doucet and A. Jasra, [*Sequential Monte Carlo samplers*](https://www.stats.ox.ac.uk/~doucet/delmoral_doucet_jasra_sequentialmontecarlosamplersJRSSB.pdf), J. R. Stat. Soc. B 68 (2006), 411–436, published article (authors’ copy), Appendix A.2, p. 435, (44), first integral representation, with the normalized incremental weights following (43).
