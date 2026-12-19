# Single-cluster limit for rotationally symmetric Eulerian opinions

**Theorem.** Fix a confidence radius $R>0$, a time step $0<\tau<1$, and a center $c\in\mathbb{R}^2$. Let $\mu_0$ be a [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) of $\mathbb{R}^2$, with finite second moment and invariant under every rotation about $c$. For each integer $t\ge 0$, define $F_t:\mathbb{R}^2\to\mathbb{R}^2$ for $x\in\mathbb{R}^2$ and update the measure by

$$
F_t(x)=x+\tau\int_{\mathbb{R}^2}\mathbf{1}_{\{\|y-x\|_2\le R\}}(y-x)\,d\mu_t(y),\qquad \mu_{t+1}=(F_t)_\#\mu_t.
$$

Here $\|\cdot\|_2$ is the Euclidean norm and $\mathbf{1}$ is the indicator of the stated condition. The [pushforward](../../../Probability/foundations/probability-measures/probability-measure-map.md) satisfies $((F_t)_\#\mu_t)(A)=\mu_t(F_t^{-1}(A))$ for every Borel set $A\subseteq\mathbb{R}^2$.

Then $\mu_t$ [converges weakly](../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-separable-metrizable-space.md) to the [Dirac measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md) $\delta_c$ of unit mass at $c$. Explicitly, for every bounded continuous $\varphi:\mathbb{R}^2\to\mathbb{R}$,

$$
\int_{\mathbb{R}^2}\varphi\,d\mu_t\longrightarrow \varphi(c)\qquad\text{as }t\to\infty.
$$

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Probability measures on a separable metrizable space form a separable metrizable space](../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-separable-metrizable-space.md)
- [Point mass on a measurable set](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)

## Proof depends on

- [Integral against a point mass](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/dirac-point-evaluation.md)

## Sources

- C. Canuto, F. Fagnani, and P. Tilli, ["An Eulerian Approach to the Analysis of Krause's Consensus Models"](https://doi.org/10.1137/100793177), *SIAM Journal on Control and Optimization* 50 (2012), no. 1, 243–265. Equations (7)–(10) give the update and its pushforward convention; Theorem 1 (pp. 247–248) gives convergence and Remark 2 (p. 248) gives the stronger Wasserstein convergence. Proposition 3 (p. 248) gives the separated atomic limit, Corollary 10 (p. 253) identifies the single atom under rotational symmetry, and §6.2 (pp. 259, 263) specifies the planar Euclidean-cutoff case.
