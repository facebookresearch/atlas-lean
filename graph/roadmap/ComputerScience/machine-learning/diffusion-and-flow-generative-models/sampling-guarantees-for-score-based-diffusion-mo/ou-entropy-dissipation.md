# Entropy dissipation along the Ornstein–Uhlenbeck process

Let $d \ge 1$ be an integer, $\gamma$ the standard Gaussian measure on $\mathbb{R}^d$
and $q = f\gamma$ a probability measure with a smooth density $f$ relative to $\gamma$.
Write $q_t$ for the forward Ornstein–Uhlenbeck marginal starting from $q$ and
$f_t = P_t f$ for its density relative to $\gamma$.
For $t \ge 0$ let $I(q_t \,\|\, \gamma)$ denote the relative Fisher information,

$$
I(q_t \,\|\, \gamma) = \int_{\mathbb{R}^d} \|\nabla \log f_t(x)\|^2\,dq_t(x),
$$

where the gradient is in the space variable and the score is needed only where $f_t>0$.
Suppose that $\int \|x\|^2\,dq(x)$, $\mathrm{KL}(q \,\|\, \gamma)$ and $I(q \,\|\, \gamma)$ are finite.
Then for every $t > 0$ the relative entropy has derivative

$$
\frac{d}{dt}\mathrm{KL}(q_t \,\|\, \gamma) = -I(q_t \,\|\, \gamma).
$$

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](ou-marginal.md)
- [Density of the forward Ornstein–Uhlenbeck marginal relative to the standard Gaussian](ou-marginal-density.md)
- [Score of a density](log-density-score.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Smooth Functions](../../../../Analysis/real-functions/multivariable-calculus/taylor-s-theorem-in-several-variables/smooth-functions.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Standard Gaussian measure via its density](../../../../Probability/distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)

## Sources

- M. Ledoux, I. Nourdin and G. Peccati, *A Stein deficit for the logarithmic Sobolev inequality*, [arXiv:1602.08235v1](https://arxiv.org/pdf/1602.08235v1), (1) on p. 1 for the functionals, pp. 4 and 8 for the hypotheses, and §3 on p. 12, the de Bruijn identity between (18) and (19). Published in *Science China Mathematics* 60 (2017), 1163–1180 (not read; unverified).
