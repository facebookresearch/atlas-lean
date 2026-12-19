# Almost sure convergence of the nearest neighbor

Let $X,X_1,X_2,\ldots$ be independent random elements with the same Borel probability law on a separable metric space $(S,d)$. For each $n\ge 1$, take a nearest point $Z_n$ to $X$ among $X_1,\ldots,X_n$. Then almost surely

$$
d(X,Z_n)=\min_{1\le i\le n}d(X,X_i)\longrightarrow 0.
$$

This holds for every choice among minimizers, in particular for the point with the least minimizing index.

## Depends on

- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Nearest Neighbor Index](../../../pac-learning/1-nearest-neighbor-rule/nearest-neighbor-index.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Continuity of measures from below and from above](../../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md)

## Sources

- T. M. Cover and P. E. Hart, [*Nearest Neighbor Pattern Classification*](https://isl.stanford.edu/~cover/papers/transIT/0021cove.pdf), IEEE Transactions on Information Theory 13(1) (1967), 21–27, §II, (1), p. 22, and §V, convergence lemma and proof, pp. 23–24.
- K. Chaudhuri and S. Dasgupta, [*Rates of convergence for nearest neighbor classification*](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Supplemental.zip), Advances in Neural Information Processing Systems 27 (2014), proceedings supplement, `nips-full.pdf`, §2, pp. 4–5, and §D, Lemma 24, p. 18, for the full-measure support step.
