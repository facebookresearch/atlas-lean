# Directional zero-set locality for weak diffusion densities

Let $X$ be the forward Itô diffusion on $[0,1]$ under hypotheses (H1) and (H2), with state dimension $d$ and diffusion columns $\sigma^1,\ldots,\sigma^\ell$. Let $p(t,\cdot)$ be the Lebesgue density of $X_t$ for almost every $t$. The weighted density estimate gives local square integrability of $p$ and its derivatives along the columns.

For each $1\le i\le\ell$, let $g_i$ be the locally square-integrable representative on $(0,1)\times\mathbb R^d$ of the spatial distribution

$$
\sigma^i\cdot\nabla_x p=\operatorname{div}_x(p\sigma^i)-p\operatorname{div}_x\sigma^i.
$$

Then for $dt\,dx$-almost every $(t,x)\in[0,1]\times\mathbb R^d$ with $p(t,x)=0$,

$$
g_i(t,x)=0\qquad\text{for every }1\le i\le\ell.
$$

The conclusion concerns the directional derivatives, not a classical gradient of $p$.

## Depends on

- [Diffusion hypotheses and backward filtration for time reversal](pardoux-diffusion-hypotheses.md)
- [Weighted density estimate along the diffusion columns](weighted-density-estimate-for-time-reversal.md)
- [Probability density function of a random variable](../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)
- [The full derivative of a distribution](../../../../Analysis/distributions/distributional-derivatives/exists-fderiv-distribution.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Local commutator control along a spatially Lipschitz diffusion field](local-commutator-control-along-a-spatially-lipschitz-diffusion-field.md)
- [The chain rule for gradients](../../../../Analysis/real-functions/multivariable-calculus/gradient/gradient-comp.md): applied only after spatial mollification.
- [Convergence in probability via subsequential a.s. convergence](../../../../Probability/convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [The inverse tangent between its nearest poles](../../../../Analysis/special-functions/elementary-transcendental-functions/principal-real-arctangent/the-inverse-tangent-between-its-nearest-poles.md)
- [Vanishing after every compactly supported smooth test](../../../../Analysis/distributions/smooth-tests-detect-almost-everywhere-vanishing/vanishing-after-every-compactly-supported-smooth.md): applied locally using cutoffs.

## Sources

The directional zero-set identity is derived here. The references below give the context for the diffusion hypotheses, the density estimate and the zero-set assertion.

- Étienne Pardoux, [*Grossissement d’une filtration et retournement du temps d’une diffusion*](https://www.numdam.org/item/SPS_1986__20__48_0.pdf), Séminaire de Probabilités XX (1986), §2, Lemma 2.1, p. 49, and §3, Lemma 3.1, p. 51 (not read; unverified).
- U. G. Haussmann and E. Pardoux, *Time reversal of diffusions*, The Annals of Probability 14(4) (1986), 1188–1205, where Pardoux (1986, p. 51) places the proof of this lemma (not read; unverified). <https://doi.org/10.1214/aop/1176992362>
