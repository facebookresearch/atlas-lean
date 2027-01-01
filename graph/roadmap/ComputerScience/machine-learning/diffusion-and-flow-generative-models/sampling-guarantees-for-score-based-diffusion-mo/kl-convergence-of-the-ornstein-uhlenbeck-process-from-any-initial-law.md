# Convergence of the Ornstein–Uhlenbeck process in KL divergence from any initial law

Let $\gamma^d$ be the standard Gaussian on $\mathbb{R}^d$, let $q$ be a probability measure on $\mathbb{R}^d$, and let $q_t$ be the law at time $t$ of the Ornstein–Uhlenbeck process $dX = -X\,dt + \sqrt2\,dB$ started from $q$, where $B$ is standard Brownian motion in $\mathbb{R}^d$. Then for every $t \ge 0$,

$$
\mathrm{KL}(q_t \,\|\, \gamma^d) \le e^{-2t}\, \mathrm{KL}(q \,\|\, \gamma^d)
$$

in $[0, \infty]$. The bound needs no hypothesis on $q$: at $t = 0$ it is an equality, and when $\mathrm{KL}(q \,\|\, \gamma^d) = \infty$, for instance when $q$ has no density with respect to $\gamma^d$, its right side is infinite.

See also [Stationarity of the standard Gaussian](ou-marginal-std-gaussian.md).

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](ou-marginal.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Standard Gaussian measure via its density](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Multidimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Forward process at time zero](ou-marginal-zero.md)
- [Density of the forward Ornstein–Uhlenbeck marginal relative to the standard Gaussian](ou-marginal-density.md)
- [Ornstein–Uhlenbeck entropy decay for smooth densities](ou-entropy-decay-smooth.md)
- [Gross' logarithmic Sobolev inequality](../../../../Probability/concentration-inequalities/transport-cost-inequalities/kl-div-with-density-std-gaussian-le.md)
- [Lower semicontinuity of the Kullback–Leibler divergence on a metric space](../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/lower-semicontinuity-under-weak-convergence/lower-semicontinuity-on-a-metric-space.md)
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md), for convergence of truncated densities and of their entropies
- [Prior reversibility of the pCN proposal](../../../../Probability/bayesian-statistics/function-space-mcmc/is-reversible-pcn-kernel.md), for the density of a forward marginal started from a truncated density
- [The heat convolution is smooth at positive time](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/heat-convolution-smooth.md), for smoothness of this density
- [Probit-Lipschitz property of Gaussian-smoothed functions](../../distribution-shift-and-robustness/certified-neural-network-verification/gaussian-smoothed-classifier-probit-lipschitzness.md), for a bound on its gradient
- [Stationarity of the standard Gaussian](ou-marginal-std-gaussian.md), for the relative entropy of this marginal, together with the next two results
- [Kl Div prod prod eq kl Div](../../../../InformationTheory/information-inequalities/gaussian-channels-and-kl-divergence/reference-output-kl-identity/kl-div-prod-prod-eq-kl-div.md)
- [Data-processing inequality for the Kullback–Leibler divergence](../../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-map-le.md)

## Sources

- S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. R. Zhang, *Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions*, [ICLR 2023](https://par.nsf.gov/servlets/purl/10502932), §2.1, (1) for the process and Appendix B.3, proof of Theorem 2, for the use of KL convergence in the [Sampling guarantee for score-based diffusion (DDPM)](tv-dist-ddpm-output-le.md). The proof cites D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*, Grundlehren der Mathematischen Wissenschaften 348 (Springer, 2014), Theorem 5.2.1 (not read; unverified).
