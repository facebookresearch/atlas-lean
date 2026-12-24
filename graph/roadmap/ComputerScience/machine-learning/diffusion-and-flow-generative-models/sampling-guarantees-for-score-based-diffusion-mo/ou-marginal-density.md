# Density of the forward Ornstein–Uhlenbeck marginal relative to the standard Gaussian

Let $d \ge 1$ be an integer and $\gamma$ the standard Gaussian measure on $\mathbb{R}^d$.
Let $q = f\gamma$ be a probability measure with a smooth density $f$ relative to $\gamma$
and $\int \|x\|^2 \, dq(x) < \infty$. Write $q_t$ for the forward Ornstein–Uhlenbeck
marginal at time $t$ starting from $q$.

For every $t \ge 0$, $q_t$ has density $P_t f$ relative to $\gamma$, where the
Ornstein–Uhlenbeck operator $P_t$ acts by Gaussian smoothing:

$$
(P_t f)(x) = \int_{\mathbb{R}^d} f\bigl(e^{-t}x + \sqrt{1-e^{-2t}}\,y\bigr)\,d\gamma(y),
\qquad x \in \mathbb{R}^d.
$$

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](ou-marginal.md)
- [Gaussian smoothing](../../../../Analysis/partial-differential-equations/parabolic-equations/gaussian-smoothing/heat.md)
- [Smooth Functions](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/smooth-functions.md)
- [Standard Gaussian measure via its density](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Prior reversibility of the pCN proposal](../../../../Probability/bayesian-statistics/function-space-mcmc/is-reversible-pcn-kernel.md)
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)

## Sources

- M. Ledoux, I. Nourdin and G. Peccati, *A Stein deficit for the logarithmic Sobolev inequality*, [arXiv:1602.08235v1](https://arxiv.org/pdf/1602.08235v1), (3) on p. 2 for the operator, §2 on p. 8 for the standing assumptions and symmetry, and §3 on p. 11 between (16) and (17) for the density. Published in *Science China Mathematics* 60 (2017), 1163–1180 (not read; unverified).
