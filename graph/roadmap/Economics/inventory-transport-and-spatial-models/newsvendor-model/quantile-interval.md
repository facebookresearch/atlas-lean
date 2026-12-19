# The interval of quantiles at a fixed level

Let $X$ be a real random variable with distribution function $F(x)=P(X\le x)$.
For $0<p<1$, let $\ell$ and $r$ be the lower and upper $p$-quantiles:

$$
\ell=\inf\{x\in\mathbb R:F(x)\ge p\},\qquad
r=\inf\{x\in\mathbb R:F(x)>p\}.
$$

Then $\ell\le r$, and the full set of $p$-quantiles is

$$
\{x\in\mathbb R:P(X<x)\le p\le F(x)\}=[\ell,r].
$$

If $\ell<r$, then $F(x)=p$ for every $x\in[\ell,r)$.

## Depends on

- [Quantile function of a real measure](../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Proof depends on

- [The quantile function as a generalized inverse of the cdf](../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md)

## Sources

- A. A. Gushchin and D. A. Borzykh, *Integrated quantile functions: properties and applications*, Modern Stochastics: Theory and Applications 4 (2017), [§2.2, (11)–(12), p. 290, and the proof of Theorem 3, (17) and the following two displays, p. 291](https://www.vmsta.org/journal/VMSTA/article/99/file/pdf) (endpoints and interval).
- C. Acerbi and D. Tasche, *On the coherence of expected shortfall*, Journal of Banking & Finance 26 (2002), 1487–1503. Numbering follows [arXiv:cond-mat/0104295v5](https://arxiv.org/abs/cond-mat/0104295v5): §2, Definition 2.1 and (2.2)–(2.3), p. 3 (level set between distinct endpoints).
