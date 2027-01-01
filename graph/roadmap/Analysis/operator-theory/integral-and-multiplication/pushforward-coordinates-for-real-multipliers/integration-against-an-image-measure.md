# Integration against an image measure

Let $\mu$ be a finite positive [measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md) on the [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) of $\mathbb R$, let $f:\mathbb R\to\mathbb R$ be Borel [measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md), and let $\nu(B)=\mu(f^{-1}(B))$ for Borel sets $B\subseteq\mathbb R$. Then every Borel function $g:\mathbb R\to[0,\infty]$ satisfies

$$
\int_{\mathbb R}g\,d\nu=\int_{\mathbb R}(g\circ f)\,d\mu,
$$

where both sides are [lower Lebesgue integrals](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md).

## Depends on

- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Approximation of nonnegative measurable functions by simple functions](../../../../MeasureTheory/integration/approximation-by-simple-functions/exists-monotone-tendsto.md): every Borel $g\ge0$ is an increasing limit of simple functions.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): the identity passes from simple functions to their increasing limits.

## Expansion

- Prove that the identity holds when $g$ is the indicator of a Borel set $B$, since the indicator of $B$ composed with $f$ is the indicator of $f^{-1}(B)$ (Teschl, 2014, §3.2, (3.68), p. 113).
- Prove that the identity for indicators extends to every Borel $g\ge0$, by linearity over simple functions and increasing limits, using the [approximation by simple functions](../../../../MeasureTheory/integration/approximation-by-simple-functions/exists-monotone-tendsto.md) and the [monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md) (stated without proof in Teschl, 2014, §3.2, (3.68), p. 113).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., online edition (SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917), read; published as AMS Graduate Studies in Mathematics 157, 2014; §3.2, (3.67)–(3.68), p. 113, where the identity is reduced to simple functions through indicators.
