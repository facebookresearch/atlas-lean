# A bounded operator on $L^2(\mathbb R^n)$ represented on bounded compactly supported inputs by an almost everywhere nonnegative locally integrable kernel preserves positivity

Let $n\ge1$, let $T$ be a bounded operator on complex $L^2(\mathbb R^n)$ with Lebesgue measure, and let $K:\mathbb R^n\times\mathbb R^n\to\mathbb C$ be locally integrable for product Lebesgue measure. Assume that for every bounded measurable $f$ vanishing outside a bounded set, $(Tf)(x)=\int K(x,y)f(y)\,dy$ for almost every $x$. The inner product is linear in the second entry.

**Lemma.** If $K(x,y)$ is real and nonnegative for almost every $(x,y)$, then $T$ preserves positivity: $Tf\ge0$ for every $f\in L^2(\mathbb R^n)$ with $f\ge0$.

## Depends on

- [Preserving and improving positivity in $L^2$](../../positivity-and-schr-dinger-ground-states/preserving-and-improving-positivity-in-l2.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), for complex $L^2(\mathbb R^n)$.
- [Integrability near every point of a subset](../../../../MeasureTheory/integration/bochner-integration-and-integrability/local-integrability-along-a-set/integrability-near-every-point-of-a-subset.md), for local integrability of $K$.

## Proof depends on

- [Almost-everywhere properties pass to almost every section](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/almost-everywhere-properties-pass-to-almost-every-section.md), for nonnegativity of $K(x,\cdot)$ almost everywhere for almost every $x$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for convergence of dominated integrals.
- Norm convergence in $L^2$ implies convergence in measure (plain text; Mathlib's `MeasureTheory.tendstoInMeasure_of_tendsto_Lp`).
- [An almost everywhere convergent subsequence from convergence in measure](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/convergence-in-measure/almost-everywhere-subsequence-from-convergence-in-measure.md), for an almost everywhere convergent subsequence.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
