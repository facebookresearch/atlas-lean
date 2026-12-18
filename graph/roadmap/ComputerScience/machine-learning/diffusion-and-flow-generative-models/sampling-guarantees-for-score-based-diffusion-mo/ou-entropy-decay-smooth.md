# Ornstein–Uhlenbeck entropy decay for smooth densities

Let $d \ge 1$ be an integer and let $\gamma$ be the standard Gaussian measure on
$\mathbb{R}^d$. Suppose the initial probability measure $q = f\gamma$ has a smooth
density $f$ relative to $\gamma$ and that $\int \|x\|^2\,dq(x)$, $\mathrm{KL}(q \,\|\, \gamma)$ and the
relative Fisher information $\int_{\mathbb{R}^d} \|\nabla f\|^2/f\,d\gamma$ are finite. For every
$t \ge 0$, the forward Ornstein–Uhlenbeck marginal $q_t$ starting from $q$ satisfies

$$
\mathrm{KL}(q_t \,\|\, \gamma) \le e^{-2t}\,\mathrm{KL}(q \,\|\, \gamma).
$$

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](ou-marginal.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Smooth Functions](../../../../Analysis/real-functions/multivariable-calculus/taylor-s-theorem-in-several-variables/smooth-functions.md)
- [Standard Gaussian measure via its density](../../../../Probability/distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Forward process at time zero](ou-marginal-zero.md)
- [Density of the forward Ornstein–Uhlenbeck marginal relative to the standard Gaussian](ou-marginal-density.md)
- [Entropy dissipation along the Ornstein–Uhlenbeck process](ou-entropy-dissipation.md)
- [Gross' logarithmic Sobolev inequality](../../../../Probability/concentration-inequalities/transport-cost-inequalities/kl-div-with-density-std-gaussian-le.md)

## Sources

- M. Ledoux, I. Nourdin and G. Peccati, *Stein's method, logarithmic Sobolev and transport inequalities*, [arXiv:1403.5855v2](https://arxiv.org/pdf/1403.5855v2), §1, (1.1) on p. 2 and the entropy bound just before (1.5) on p. 4. Section 2.3, which assumes finite Fisher information (p. 10), derives the bound from the de Bruijn identity (2.13), its integrated form (2.14) on p. 11 and the Gaussian logarithmic Sobolev inequality, see (2.23) on p. 14. Published in *Geometric and Functional Analysis* 25 (2015), 256–306 (not read; unverified).
