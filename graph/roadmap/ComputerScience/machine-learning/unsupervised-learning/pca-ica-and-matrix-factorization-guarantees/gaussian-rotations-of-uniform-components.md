# Gaussian rotations of uniform components

Let $n\ge 1$ and $Q=(0,1)^n$. Write $\Phi$ for the standard normal cumulative distribution function and $\Phi^{-1}$ for its quantile on $(0,1)$, both applied coordinatewise to vectors. For any real $n\times n$ matrix $R$ with $R^\top R=I_n$, define

$$
A_R(u)=\Phi\bigl(R\Phi^{-1}(u)\bigr),\qquad u\in Q.
$$

Then $A_R$ is a bijection of $Q$ onto itself that preserves the uniform law. In particular, for any random vector $X$ and measurable map $g$ from its state space into $Q$, if $g(X)$ has independent uniform coordinates on $(0,1)$, so does $A_R(g(X))$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Lebesgue measure on $(0,1)$](../../../../MeasureTheory/lp-spaces/weak-convergence-in-lp-spaces/bounded-almost-everywhere-convergent-sequences/i01.md)
- [Standard normal CDF](../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Gaussian (normal) distribution on the real line](../../../../Probability/distributions/continuous/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Continuous cdf gaussian Real](../../../../Probability/distributions/continuous/continuity-of-the-gaussian-cdf/continuous-cdf-gaussian-real.md)
- [Strict Mono cdf gaussian Real](../../../../Probability/distributions/continuous/continuity-of-the-gaussian-cdf/strict-mono-cdf-gaussian-real.md)
- [The quantile inverts a strictly increasing distribution function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/cdf-quantile-cdf-of-strict-mono.md)
- [Quantile inversion under a continuous cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/cdf-cdf-quantile-eq-of-continuous.md)
- [Inverse transform sampling](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/inverse-transform-sampling/map-cdf-quantile-restrict-icc.md)
- [The standard Gaussian has a density](../../../../Probability/distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-eq-with-density.md)
- [Change of variables for densities](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/densities-under-a-change-of-variables-normalizin/map-with-density-eq-with-density-abs-det.md)
- [Probability integral transform](../../../../Probability/distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)

## Sources

- L. Gresele, J. von Kügelgen, V. Stimper, B. Schölkopf and M. Besserve, [*Independent mechanism analysis, a new concept?*](https://proceedings.neurips.cc/paper/2021/file/edc27f139c3b4e4bb29d1cdbc45663f9-Paper.pdf), NeurIPS 2021, §2.1, Definition 2.5, (5) and the paragraph below, p. 4, for the Gaussian rotation and preservation of the law.
- F. Locatello et al., [*Challenging Common Assumptions in the Unsupervised Learning of Disentangled Representations*](https://proceedings.mlr.press/v97/locatello19a/locatello19a.pdf), ICML 2019, PMLR 97, §3, Theorem 1, [full paper, Appendix A, PDF p. 12](https://proceedings.mlr.press/v97/locatello19a/locatello19a-supp.pdf#page=12): the intermediate transformation of the uniform vector, before returning to the original marginals.
- R. Vershynin, [*High-Dimensional Probability: An Introduction with Applications in Data Science*](https://www.math.uci.edu/~rvershyn/papers/HDP-book/HDP-1.pdf#page=58), first edition, author copy dated 20 May 2024, §3.3.2, (3.4) and Proposition 3.3.2, p. 50, for invariance of the standard Gaussian under every orthogonal matrix.
- A. Hyvärinen and P. Pajunen, [*Nonlinear Independent Component Analysis: Existence and Uniqueness Results*](https://www.cs.helsinki.fi/u/ahyvarin/papers/NN99.pdf), revised submission to *Neural Networks*, 21 September 1998, §2.2, p. 7, for postcomposition with a measure-preserving bijection of the cube.
