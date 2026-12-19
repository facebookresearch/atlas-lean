# Expected excess risk rate for nearest neighbor voting

Let $\mu$ be a Borel regular probability on a separable metric space and $\eta$ a measurable binary regression function. Assume $(\alpha,L)$-smoothness in ball mass and the $\beta$-margin condition with constant $C$, including ties at $1/2$.

For the nearest neighbor vote trained on $n$ independent observations the choice of neighbor count and the resulting rate are

$$
k=\left\lceil k_0 n^{2\alpha/(2\alpha+1)}\right\rceil,\qquad
\mathbb E_n R_{n,k}-R^*\le C_0 n^{-\alpha(\beta+1)/(2\alpha+1)}.
$$

The positive constants $k_0,C_0$ depend only on $\alpha,\beta,L,C$. The expectation averages the risk on an independent test pair over the training sample. The bound holds for every $n$ with $2k\le n$; the source gives the power law without a rounding rule.

## Depends on

- [Nearest neighbor voting, Bayes disagreement and risk](nearest-neighbor-vote-and-risk.md)
- [Regression smoothness in the mass of a ball](regression-smoothness-in-ball-mass.md)
- [Binary margin condition including Bayes ties](binary-margin-including-bayes-ties.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Independent random variables](../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [Effective boundary for nearest neighbor voting](effective-boundary-for-nearest-neighbor-voting.md)
- The pointwise risk identity (1), the radius and vote estimates of Lemmas 7 to 9, the pointwise and integrated bounds of Lemmas 20 and 21 and the full-measure support property of Lemma 24 in the supplement.

## Sources

- K. Chaudhuri and S. Dasgupta, [*Rates of convergence for nearest neighbor classification*](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Paper.pdf), Advances in Neural Information Processing Systems 27 (2014), §2, p. 4, §2.2.1, p. 5, and §2.2.3, Theorem 4(b), pp. 6–7; [proceedings supplement](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Supplemental.zip), `nips-full.pdf`, §A.2, Lemmas 7 to 9, pp. 10–11, §C.3, (5), (6) and proof of Theorem 4(b), Lemmas 20 and 21, pp. 15–17, and §D, Lemma 24, p. 18.
