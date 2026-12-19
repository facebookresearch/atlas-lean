# Exponential fractional Brownian motion has conditional full support

Let $X$ be a fractional Brownian motion with Hurst parameter $H \in (0, 1)$, that is, a centered Gaussian process with continuous paths and covariance $\frac12 (t^{2H} + s^{2H} - |t - s|^{2H})$, let $\sigma \ne 0$ and let $f : [0, T] \to \mathbb R$ be continuous. Then $S_t = \exp(\sigma X_t + f(t))$, $t \in [0, T]$, has [conditional full support](../consistent-price-systems-and-face-lifting/conditional-full-support.md) with respect to its natural filtration, made right-continuous and complete.

## Depends on

- [Conditional full support and consistent price systems](../consistent-price-systems-and-face-lifting/conditional-full-support.md)

## Proof depends on

- [Dense range of a weighted Riemann–Liouville operator](dense-range-of-weighted-riemann-liouville-operators.md)
- [Brownian Volterra representation of fractional Brownian motion](brownian-volterra-representation-of-fractional-brownian-motion.md)
- [Conditional Gaussian law of fractional Brownian motion](conditional-gaussian-law-of-fractional-brownian-motion.md)
- [Support of the fractional Brownian innovation](support-of-the-fractional-brownian-innovation.md)
- [Fractional integral factorization of the fractional Brownian kernel](fractional-integral-factorization-of-the-fractional-brownian-kernel.md)

## Expansion


The [Brownian Volterra representation](brownian-volterra-representation-of-fractional-brownian-motion.md) identifies the past filtration, and the [conditional Gaussian law](conditional-gaussian-law-of-fractional-brownian-motion.md) separates the past-dependent mean from the future innovation. The [support of the innovation](support-of-the-fractional-brownian-innovation.md) is the uniform closure of the truncated kernel range. Choosing the kernel given by the [fractional integral factorization](fractional-integral-factorization-of-the-fractional-brownian-kernel.md) gives two factors to which the [weighted dense-range lemma](dense-range-of-weighted-riemann-liouville-operators.md) applies when $H<1/2$. To complete the proof, establish density for $1/2<H<1$, handle the Brownian case $H=1/2$, and show that the path map $x\mapsto\exp(\sigma x+f)$ carries conditional support on real paths starting at $X_v$ to conditional support on positive paths starting at $S_v$, without changing the natural filtration.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 4.2, Proposition 4.2 and its proof, with Lemmas 4.3 and 4.4.
