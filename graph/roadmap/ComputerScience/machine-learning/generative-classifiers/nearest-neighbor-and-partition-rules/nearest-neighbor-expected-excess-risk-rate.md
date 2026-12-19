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
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Regression averages on augmented nearest neighbor balls](augmented-nearest-neighbor-ball-average.md)
- [Conditional sampling inside an augmented nearest neighbor ball](conditional-sampling-in-an-augmented-ball.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Effective boundary for nearest neighbor voting](effective-boundary-for-nearest-neighbor-voting.md)
- The pointwise risk identity (1), the radius and vote estimates of Lemmas 7 to 9, the pointwise and integrated bounds of Lemmas 20 and 21 and the full-measure support property of Lemma 24 in the supplement.
- [Continuity from below for increasing families of sets](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- The open-ball comparison at a positive radius uses the closed-ball bounds at all smaller positive radii (supplement, Lemmas 7 and 26). At radius zero the positive-mass augmented ball has regression average $\eta(x)$.
- Transfer to index ties uses invariance of the i.i.d. sample law under a single independent permutation, the order of the marks shared by all queries (§A.1).

## Sources

- K. Chaudhuri and S. Dasgupta, [*Rates of convergence for nearest neighbor classification*](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Paper.pdf), Advances in Neural Information Processing Systems 27 (2014), §2, p. 4, §2.2.1, p. 5, and §2.2.3, Theorem 4(b), pp. 6–7; [proceedings supplement](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Supplemental.zip), `nips-full.pdf`, §§A.1 and A.2, Lemmas 7 to 9, pp. 10–11, §C.3, (5), (6) and proof of Theorem 4(b), Lemmas 20 and 21, pp. 15–17, and §D, Lemmas 24 to 26, pp. 18–19.
- For invariance under a fixed reindexing of the finite product law: [Mathlib, `MeasureTheory.measurePreserving_piCongrLeft`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Pi.lean#L712-L741).
