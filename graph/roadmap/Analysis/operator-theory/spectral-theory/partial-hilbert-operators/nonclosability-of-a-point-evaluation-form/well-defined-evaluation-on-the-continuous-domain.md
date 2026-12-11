# Well-defined evaluation on the continuous domain

The domain $V$ of the point-evaluation form is dense in $L^2((0,1),dx;\mathbb C)$. Two continuous functions on $[0,1]$ representing the same element of $V$ agree throughout $[0,1]$. Thus $q_c$ is well-defined and nonnegative on this dense domain, for every $c\in[0,1]$. This does not define point evaluation on all $L^2$ classes.

## Depends on

- [Point-evaluation form on continuous representatives](point-evaluation-form-on-continuous-representatives.md)

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): restrict to the interval after extending a square-integrable function by zero; smooth approximants restrict to continuous functions on the closed interval.
- [Lebesgue measure of a half-open interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md): if the continuous representatives differ at a point, they differ in a relative neighborhood containing an interval of positive length, even at an endpoint.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=93), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.3, pp. 80–81, point-evaluation example before Theorem 2.14; density of smooth compactly supported functions, §0.6, Theorem 0.40, p. 36.
- Pinned Mathlib: [MeasureTheory.Measure.eqOn_of_ae_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L132-L134 "MeasureTheory.Measure.eqOn_of_ae_eq") gives equality on the closed interval for continuous representatives agreeing almost everywhere there; it does not assert nonclosability.
