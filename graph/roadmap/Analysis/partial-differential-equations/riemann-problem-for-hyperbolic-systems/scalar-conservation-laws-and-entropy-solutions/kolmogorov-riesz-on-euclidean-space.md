# Kolmogorov–Riesz criterion in $L^p(\mathbb R^n)$

Let $n\ge 1$ be an integer, $1\le p<\infty$, and $\mathcal F\subseteq L^p(\mathbb R^n)$, with real values and Lebesgue measure. The family $\mathcal F$ is totally bounded in the $L^p$ norm if and only if it satisfies all three conditions below. Total boundedness means that finitely many norm balls of any prescribed positive radius suffice to cover $\mathcal F$.

1. **Norm bound.** There is a finite $M$ with $\|f\|_p\le M$ for all $f\in\mathcal F$.
2. **Tails.** For each $\varepsilon>0$ there is an $R>0$ such that

    $$
    \int_{|x|>R}|f(x)|^p\,dx<\varepsilon^p\qquad(f\in\mathcal F).
    $$

3. **Translations.** For each $\varepsilon>0$ there is a $\delta>0$ such that

    $$
    \int_{\mathbb R^n}|f(x+h)-f(x)|^p\,dx<\varepsilon^p
    \qquad(f\in\mathcal F,\ h\in\mathbb R^n,\ |h|<\delta).
    $$

The lengths of $x$ and $h$ are Euclidean.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Total boundedness from maps that distinguish separated points](total-boundedness-from-separating-maps.md): the maps in the sufficiency proof take averages on finitely many cubes.
- [Heine–Borel theorem](../../../../Topology/metric-spaces/heine-borel.md): bounded images in finite-dimensional spaces.
- [Compactness, completeness and total boundedness](../../../../Topology/uniform-spaces/compact-iff-complete-totally-bounded.md)
- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md): averages on the cubes.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md): translation invariance of Lebesgue measure.
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): translation continuity for a single function in the necessity proof.

## Sources

- H. Hanche-Olsen and H. Holden, [*The Kolmogorov–Riesz compactness theorem*](https://arxiv.org/pdf/0906.4883v2#page=3), *Expositiones Mathematicae* 28 (2010), 385–394. Version read: arXiv:0906.4883v2, §3, Theorem 5 and proof, pp. 3–4, and Remark 6(I), p. 5.
