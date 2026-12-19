# Infinitely many uniformity-preserving maps that mix every coordinate

Let $n\ge 2$ and $Q=(0,1)^n$. For a real orthogonal $n\times n$ matrix $R$, let $A_R$ be the Gaussian rotation of the cube, using the standard normal quantile followed by $R$ and the standard normal distribution function.

There are infinitely many distinct such bijections $A_R:Q\to Q$ preserving the uniform law for which every output depends on every input in the following sense: for Lebesgue-almost every $u\in Q$,

$$
\frac{\partial (A_R)_i}{\partial u_j}(u)\ne 0\qquad(1\le i,j\le n).
$$

## Depends on

- [Gaussian rotations of uniform components](gaussian-rotations-of-uniform-components.md)
- [Standard normal CDF](../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Lebesgue measure on $(0,1)$](../../../../MeasureTheory/lp-spaces/weak-convergence-in-lp-spaces/bounded-almost-everywhere-convergent-sequences/i01.md)
- [Partial derivative along a coordinate axis](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Householder Matrix](../../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/householder-matrix.md)
- [Has Deriv At std Normal cdf](../../../../Probability/distributions/continuous/continuity-of-the-gaussian-cdf/has-deriv-at-std-normal-cdf.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Expansion

- The derivative calculation differentiates the standard normal quantile, the known inverse of the standard normal distribution function, on $(0,1)$. It needs only the one-variable fact that a continuous local left inverse of a function with nonzero derivative $f'(a)$ at $a$ has derivative $1/f'(a)$ at $f(a)$, not the general inverse function theorem. No page states this fact yet; add one from a settled source and link it under `## Proof depends on`, after which this page needs no further breakdown.

## Sources

- F. Locatello et al., [*Challenging Common Assumptions in the Unsupervised Learning of Disentangled Representations*](https://proceedings.mlr.press/v97/locatello19a/locatello19a.pdf), ICML 2019, PMLR 97, §3, Theorem 1, [full paper, Appendix A, PDF p. 12](https://proceedings.mlr.press/v97/locatello19a/locatello19a-supp.pdf#page=12): the uniform-cube stage of the proof, using Householder matrices with no zero entries and the coordinate derivative calculation. Only the transformation on the open cube is at issue here.
