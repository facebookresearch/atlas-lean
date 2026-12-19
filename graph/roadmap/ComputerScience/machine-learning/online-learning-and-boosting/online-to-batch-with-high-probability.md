# Online-to-batch conversion with high probability

Let $d$ be a natural number and $K\subseteq\mathbb R^d$ a nonempty convex hypothesis class.
Run online convex optimization for $T\ge 1$ rounds on i.i.d. examples $z_t$ of law $D$.
For each example $z$, the loss $w\mapsto\ell(w,z)$ is convex on $K$ and takes values in $[0,1]$.
The algorithm chooses $w_t\in K$ from the previous losses only. Assume the incurred losses and the risk of the
averaged hypothesis are measurable functions of the sample. Let $R_T$ be a deterministic regret bound:
for every sequence of losses $f_t=\ell(\cdot,z_t)$ and every $u\in K$,

$$
\sum_{t=1}^T\big(f_t(w_t)-f_t(u)\big)\le R_T.
$$

Let $w^*\in K$ minimize the risk $L_D(w)=\mathbb E_{z\sim D}\ell(w,z)$ over $K$.
For $0<\delta<1$, with probability at least $1-\delta$ over the sample, the averaged hypothesis $\bar w_T$ satisfies

$$
L_D(\bar w_T)\le\frac{1}{T}\sum_{t=1}^T L_D(w_t)
\le L_D(w^*)+\frac{R_T}{T}+\sqrt{\frac{8\log(2/\delta)}{T}}.
$$

The logarithm is natural. For $\delta\ge 1$ the confidence requirement is vacuous.

This page covers only algorithms whose choices depend on the previous loss functions, and a risk that attains
its minimum on $K$. For choices that may depend on the previous examples, the bound in expectation against
each fixed comparator is [online-to-batch conversion in expectation](online-to-batch-in-expectation.md). A
regret bound $R_T$ valid against every comparator on every sequence bounds each expected regret $R_T(u)$
there, so it gives $\mathbb E[L_D(\bar w_T)]-\inf_{u\in K}L_D(u)\le R_T/T$ without assuming that the infimum
is attained.

## Depends on

- [Online learning on i.i.d. examples](online-learning-on-independent-examples.md)
- [Averaged online hypothesis](averaged-online-hypothesis.md)
- [Online convex optimization protocol and projected online gradient descent](online-convex-optimization-algorithms/online-convex-optimization-and-projected-ogd.md)
- [Expected risk](../generalization-bounds-and-concentration/risk.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Convex and strictly convex functions](../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)

## Proof depends on

- [Conditional mean of the online loss](conditional-mean-of-online-loss.md)
- [Martingales, submartingales and supermartingales](../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Azuma's inequality](../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Integrals of convex functions are convex](../../../Analysis/convex-analysis-and-variations/convex-functions/operations-preserving-convexity/integrals-of-convex-functions-are-convex.md)
- [Finite Jensen inequality for concave functions](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md): applied to the negative risk.

## Related results

- [Online-to-batch conversion in expectation](online-to-batch-in-expectation.md): any fixed comparator, choices from the previous examples.
- [Measure Real risk average gt le zero one](online-learning/measure-real-risk-average-gt-le-zero-one.md): risk of the average against a fixed comparator.
- [Zinkevich's regret bound for projected online gradient descent](online-convex-optimization-algorithms/zinkevich-ogd-regret-bound.md): a regret guarantee for a particular algorithm.
- [Azuma–Hoeffding inequality for conditionally sub-Gaussian increments](../../../Probability/concentration-inequalities/sub-gaussian-random-variables-and-tail-bounds/measure-sum-ge-le-of-has-cond-subgaussian-mgf.md)

## Sources

- Elad Hazan, [*Introduction to Online Convex Optimization*](https://arxiv.org/pdf/1909.05207v3), 2nd ed., author’s copy (arXiv:1909.05207v3, 2023), §1.1, (1.1) (pp. 2–3), §9.2, Algorithm 29 and Theorem 9.5 (p. 158), Theorem 9.7 (p. 160) and §9.2.2, (9.4)–(9.5) and the final display of the proof (pp. 160–162).
- Shai Shalev-Shwartz, [*Online Learning and Online Convex Optimization*](https://www.cs.huji.ac.il/~shais/papers/OLsurvey.pdf), Foundations and Trends in Machine Learning 4(2) (2011), §5, Corollary 5.2 and the remark after it (p. 189), for the bound in expectation from a uniform regret bound.
