# Nearest neighbor voting, Bayes disagreement and risk

Let $(\mathcal X,\rho)$ be a separable metric space with a Borel regular probability $\mu$: open sets are measurable and every subset has a Borel superset of the same outer measure. A binary observation $(X,Y)$ has $X\sim\mu$ and, given $X=x$, label $Y\in\{0,1\}$ with probability $\eta(x)$ of $1$, for a measurable $\eta:\mathcal X\to[0,1]$.

Take $n$ independent training observations $(X_i,Y_i)$ of this law and an independent test pair $(X,Y)$ of the same law. At $x$, sort the sample by increasing distance to $x$, putting the smaller sample index first at equal distances. Write $Y^{(i)}(x)$ for the label in position $i$.

For integers $1\le k\le n$, the vote and the Bayes decision are

$$
g_{n,k}(x)=\mathbf 1\left\{\sum_{i=1}^k Y^{(i)}(x)\ge k/2\right\},\qquad
g(x)=\mathbf 1\{\eta(x)\ge 1/2\}.
$$

With the training sample fixed, define the disagreement and risk by

$$
D_{n,k}=\Pr_X(g_{n,k}(X)\ne g(X)),\qquad R_{n,k}=\Pr_{X,Y}(g_{n,k}(X)\ne Y).
$$

Write $R^*=\mathbb E_X\min\{\eta(X),1-\eta(X)\}$ for Bayes risk. The symbols $\Pr_n$ and $\mathbb E_n$ refer to randomness in the training sample.

## Depends on

- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Binary Label Kernel](../../pac-learning/1-nearest-neighbor-classification/binary-label-kernel.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Product σ-algebra of a family of measurable spaces](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Nearest Neighbor Index](../../pac-learning/1-nearest-neighbor-rule/nearest-neighbor-index.md)
- [One Nearest Neighbor](../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)
- [Bayes-risk formula](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-eq-lintegr.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- K. Chaudhuri and S. Dasgupta, [*Rates of convergence for nearest neighbor classification*](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Paper.pdf), Advances in Neural Information Processing Systems 27 (2014), §1, p. 1, §2, p. 4, and §2.1, p. 5.
