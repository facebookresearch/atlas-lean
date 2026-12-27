# Diffusion derivatives on the zero set of the density

For the forward Itô diffusion $X$ on $[0,1]$ satisfying (H1) and (H2), let $p(t,\cdot)$ be the Lebesgue density of $X_t$ for almost every $t$. Write $d$ for the state dimension and $\sigma^1,\ldots,\sigma^\ell$ for the diffusion columns. For each $1\le i\le\ell$,

$$
(\sigma^i\cdot\nabla_x p)(t,x)=0
\quad\text{for }dt\,dx\text{-almost every }(t,x)\in[0,1]\times\mathbb R^d
\text{ with }p(t,x)=0.
$$

Here the dot product with the distributional spatial gradient denotes its locally square-integrable representative.

## Depends on

- [Diffusion hypotheses and backward filtration for time reversal](pardoux-diffusion-hypotheses.md)
- [Weighted density estimate along the diffusion columns](weighted-density-estimate-for-time-reversal.md)
- [Probability density function of a random variable](../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)
- [The full derivative of a distribution](../../../../Analysis/distributions/distributional-derivatives/exists-fderiv-distribution.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Expansion

Prove that each locally square-integrable representative of $\sigma^i\cdot\nabla_x p$ vanishes almost everywhere on $\{p=0\}$ under (H1) and (H2), without assuming a classical gradient for $p$.

## Sources

- Étienne Pardoux, [*Grossissement d’une filtration et retournement du temps d’une diffusion*](https://www.numdam.org/item/SPS_1986__20__48_0.pdf), Séminaire de Probabilités XX (1986), §2, Lemma 2.1, p. 49, and §3, Lemma 3.1, p. 51.
- U. G. Haussmann and E. Pardoux, *Time reversal of diffusions*, The Annals of Probability 14(4) (1986), 1188–1205, where Pardoux (1986, p. 51) places the proof of this lemma (not read; unverified). <https://doi.org/10.1214/aop/1176992362>
