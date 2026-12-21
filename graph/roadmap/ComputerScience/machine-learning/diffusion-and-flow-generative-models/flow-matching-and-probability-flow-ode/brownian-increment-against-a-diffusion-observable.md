# A Brownian increment tested against a later diffusion value

Let $X$ be the forward Itô diffusion in $\mathbb R^d$ under hypotheses (H1) and (H2), driven by $W$ in $\mathbb R^\ell$. Write $\sigma^i$ for column $i$ of its diffusion matrix and $p(u,\cdot)$ for the Lebesgue density of $X_u$ for almost every $u$.

Fix $0\le s<t\le 1$ and a bounded measurable function $g:\mathbb R^d\to\mathbb R$ with compact support. Let $v(u,x)$ denote the expectation of $g(X_t)$ for the diffusion started at $x$ at time $u\le t$. For $1\le i\le\ell$,

$$
\mathbb E\big[(W_t^i-W_s^i)g(X_t)\big]
=-\int_s^t\int_{\mathbb R^d}v(u,x)\,\operatorname{div}_x(p\sigma^i)(u,x)\,dx\,du.
$$

The divergence is the sum of the distributional spatial derivatives $\partial_{x_j}(p\sigma^i_j)$ over $1\le j\le d$, where $\sigma^i_j$ is component $j$ of column $i$. It is a function on $(0,1)\times\mathbb R^d$, square-integrable against $(1+|x|^m)^{-1}\,dx\,du$ for the exponent $m$ of the weighted density estimate, and the double integral converges absolutely.

## Depends on

- [Diffusion hypotheses and backward filtration for time reversal](pardoux-diffusion-hypotheses.md)
- [Weighted density estimate along the diffusion columns](weighted-density-estimate-for-time-reversal.md)
- [Multidimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Probability density function of a random variable](../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)
- [The full derivative of a distribution](../../../../Analysis/distributions/distributional-derivatives/exists-fderiv-distribution.md)

## Proof depends on

- [Weighted density estimate along the diffusion columns](weighted-density-estimate-for-time-reversal.md)
- [Change of variables formula for expected values](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)
- [Weighted square integral of a diffusion transition expectation](weighted-transition-estimate-for-time-reversal.md)
- [Multidimensional Itô formula and covariation](../../../../Probability/stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Itô isometry for progressive integrands](../../../../Probability/stochastic-calculus/it-integral/lintegral-ito-integral-sq-of-is-progress.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Bounded sequences in a uniformly convex Banach space have weakly convergent subsequences](../../../../Analysis/banach-spaces/geometry-of-banach-spaces/exists-subseq-tendsto-real-dual-of-norm.md)

## Expansion

1. For smooth $g$ and the smooth coefficient approximation in Lemma 4.1, establish $C^{1,2}$ regularity of the transition expectation and show that it solves the backward Kolmogorov equation with terminal value $g$.
2. Prove weak convergence of the diffusion laws under the coefficient approximation in Lemma 4.1, both for the given initial law and for each starting pair $(u,x)$.

## Sources

- Étienne Pardoux, [*Grossissement d’une filtration et retournement du temps d’une diffusion*](https://www.numdam.org/item/SPS_1986__20__48_0.pdf), Séminaire de Probabilités XX (1986), §3, Lemma 3.2, p. 51, and §4, equation (3) and Lemma 4.1, pp. 53–54.
