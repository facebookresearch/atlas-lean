# Weighted density estimate along the diffusion columns

Let $X$ be the forward Itô diffusion on $[0,1]$ under hypotheses (H1) and (H2), with state dimension $d$ and diffusion columns $\sigma^1,\ldots,\sigma^\ell$. For Lebesgue-almost every $t\in[0,1]$, the law of $X_t$ has a Lebesgue density $p(t,\cdot)$. For some natural number $m$,

$$
\int_0^1\int_{\mathbb R^d}
\frac{p(t,x)^2+\sum_{i=1}^\ell |(\sigma^i\cdot\nabla_x p)(t,x)|^2}{1+|x|^m}\,dx\,dt<\infty.
$$

The spatial derivatives are distributional. Each $\sigma^i\cdot\nabla_x p$ is represented by a locally square-integrable function on $(0,1)\times\mathbb R^d$; the dot denotes the Euclidean inner product.

## Depends on

- [Diffusion hypotheses and backward filtration for time reversal](pardoux-diffusion-hypotheses.md)
- [Probability density function of a random variable](../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)
- [The full derivative of a distribution](../../../../Analysis/distributions/distributional-derivatives/exists-fderiv-distribution.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Expansion

1. Establish that the law of $X_t$ has a density for almost every $t$ under (H1) and (H2).
2. Prove the weighted square-integrability bound for the density and its distributional derivatives along the diffusion columns with one common exponent $m$.

## Sources

- Étienne Pardoux, [*Grossissement d’une filtration et retournement du temps d’une diffusion*](https://www.numdam.org/item/SPS_1986__20__48_0.pdf), Séminaire de Probabilités XX (1986), §2, Lemma 2.1 and the paragraph following it, p. 49.
- U. G. Haussmann and E. Pardoux, *Time reversal of diffusions*, The Annals of Probability 14(4) (1986), 1188–1205, where Pardoux (1986, p. 49) places the proof of this estimate (not read; unverified). <https://doi.org/10.1214/aop/1176992362>
