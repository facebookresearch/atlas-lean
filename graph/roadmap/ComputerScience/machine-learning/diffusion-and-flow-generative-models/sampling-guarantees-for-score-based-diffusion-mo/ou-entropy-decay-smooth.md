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
- [Smooth Functions](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/smooth-functions.md)
- [Standard Gaussian measure via its density](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Forward process at time zero](ou-marginal-zero.md)
- [Stationarity of the standard Gaussian](ou-marginal-std-gaussian.md)
- [Kl Div prod prod eq kl Div](../../../../InformationTheory/information-inequalities/gaussian-channels-and-kl-divergence/reference-output-kl-identity/kl-div-prod-prod-eq-kl-div.md)
- [Data-processing inequality for the Kullback–Leibler divergence](../../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-map-le.md)
- [Density of the forward Ornstein–Uhlenbeck marginal relative to the standard Gaussian](ou-marginal-density.md)
- [Gross' logarithmic Sobolev inequality](../../../../Probability/concentration-inequalities/transport-cost-inequalities/kl-div-with-density-std-gaussian-le.md)

## Expansion

1. Prove or cite a proof that under the hypotheses above, for every $t>0$ the Ornstein–Uhlenbeck flow satisfies the entropy dissipation identity

    $$
    \frac{d}{dt}\mathrm{KL}(q_t\,\|\,\gamma)=-I(q_t\,\|\,\gamma),
    \qquad I(q_t\,\|\,\gamma)=\int_{\mathbb{R}^d}\|\nabla\log f_t(x)\|^2\,dq_t(x),
    $$

    where $f_t$ is the density of $q_t$ relative to $\gamma$.

## Sources

- M. Ledoux, I. Nourdin and G. Peccati, *Stein's method, logarithmic Sobolev and transport inequalities*, [arXiv:1403.5855v2](https://arxiv.org/pdf/1403.5855v2), §1, (1.1) on p. 2 and the entropy bound just before (1.5) on p. 4. Section 2.3, p. 14, gives (2.23) from the de Bruijn identity (2.13) and the Gaussian logarithmic Sobolev inequality (1.1). The reduction to finite Fisher information on p. 10 concerns the proof of (2.6). Published in *Geometric and Functional Analysis* 25 (2015), 256–306 (not read; unverified).
- D. Chafaï, [*From Boltzmann to random matrices and beyond*](https://afst.centre-mersenne.org/item/10.5802/afst.1459.pdf), Ann. Fac. Sci. Toulouse Math. (6) 24 (2015), §1.7, Table 1 on p. 652 and the monotonicity inequality on p. 653 with $s=0$ and $\beta=1$, for the bound by the initial relative entropy. The formal derivation on pp. 653–654 does not specify sufficient regularity hypotheses for the entropy derivative (see p. 651).
