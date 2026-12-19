# Positive pairs and spherical encoders

Let $n$ be the input dimension and $m\ge 1$ the feature dimension. Use the Borel sets on Euclidean spaces and on the unit sphere

$$
S^{m-1}=\{u\in\mathbb R^m:\|u\|_2=1\}.
$$

The data law $P$ is a probability measure on $\mathbb R^n$. A positive pair $(X,Y)$ has a joint law $Q$ on $\mathbb R^n\times\mathbb R^n$ such that $(Y,X)$ also has law $Q$ and both $X$ and $Y$ have law $P$.

A spherical encoder is a measurable map $f:\mathbb R^n\to S^{m-1}$. Its feature law $f_*P$ assigns to each Borel set $D$ on the sphere the probability $P(f^{-1}(D))$.

## Depends on

- [Unit sphere](../../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

None.

## Sources

- T. Wang and P. Isola, [*Understanding contrastive representation learning through alignment and uniformity on the hypersphere*](https://proceedings.mlr.press/v119/wang20k.html), ICML 2020, PMLR 119, §3, assumption before (1), p. 9931; §4.2, p. 9933; [supplement](https://proceedings.mlr.press/v119/wang20k/wang20k-supp.pdf), §S-1.2, PDF pp. 4-5, text after (6).
