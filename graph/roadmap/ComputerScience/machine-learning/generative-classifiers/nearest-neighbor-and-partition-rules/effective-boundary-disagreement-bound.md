# An effective boundary bound for nearest neighbor disagreement

Take the nearest neighbor vote on a separable metric space with a Borel regular feature probability $\mu$ and measurable binary regression function $\eta$. For integers $1\le k<n$ and $0<\delta<1$, the parameters are

$$
p=\frac{k/n}{1-\sqrt{(4/k)\ln(2/\delta)}},\qquad
\Delta=\min\left\{\frac12,\sqrt{\frac{\ln(2/\delta)}{k}}\right\}.
$$

Where this gives a probability level $p$ (positive denominator and $p\le1$), the disagreement with the Bayes decision satisfies

$$
\Pr_n\!\left(D_{n,k}\le\delta+\mu(\partial_{p,\Delta})\right)\ge1-\delta.
$$

Here $D_{n,k}$ measures disagreement on an independent test feature, and the outer probability is over the training sample.

## Depends on

- [Nearest neighbor voting, Bayes disagreement and risk](nearest-neighbor-vote-and-risk.md)
- [Effective boundary for nearest neighbor voting](effective-boundary-for-nearest-neighbor-voting.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Regression averages on augmented nearest neighbor balls](augmented-nearest-neighbor-ball-average.md)
- [Conditional sampling inside an augmented nearest neighbor ball](conditional-sampling-in-an-augmented-ball.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Continuity from above of a finite measure, real-valued form](../../../../Probability/correlation-inequalities/harris-fkg-bk/harris-inequality/ih-tendsto-measure-real-i-inter.md)
- The augmented-ball decomposition and the radius and vote tail bounds (supplement, Lemmas 7 to 9), with the ball comparisons of Lemmas 23, 25 and 26.
- [Continuity from below for increasing families of sets](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- The open-ball comparison at a positive radius uses the closed-ball bounds at all smaller positive radii (supplement, Lemmas 7 and 26). At radius zero the positive-mass augmented ball has regression average $\eta(x)$.
- Transfer to index ties uses invariance of the i.i.d. sample law under a single independent permutation, the order of the marks shared by all queries (§A.1).

## Sources

- K. Chaudhuri and S. Dasgupta, [*Rates of convergence for nearest neighbor classification*](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Paper.pdf), Advances in Neural Information Processing Systems 27 (2014), §2, p. 4, and §2.3, Theorem 5, p. 7; [proceedings supplement](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Supplemental.zip), `nips-full.pdf`, §§A.1 and A.2, Lemmas 7 to 9 and proof of Theorem 5, pp. 10–11, and §D, Lemmas 23, 25 and 26, pp. 18–19.
- For invariance under a fixed reindexing of the finite product law: [Mathlib, `MeasureTheory.measurePreserving_piCongrLeft`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Pi.lean#L712-L741).
