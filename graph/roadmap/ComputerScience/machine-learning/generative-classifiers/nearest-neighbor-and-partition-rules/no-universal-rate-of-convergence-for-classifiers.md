# No classifier has a universal rate of convergence

No classification rule converges at a universal rate: for any rule and any sequence tending to zero, some distribution with zero Bayes risk makes the expected error exceed that sequence.

**Theorem (no universal rate).** Let $\{a_n\}$ be a sequence of positive numbers converging to zero with $1/16\ge a_1\ge a_2\ge\cdots$. For every sequence of classification rules $g_n$ on $\mathbb R^d\times\{0,1\}$ (each $g_n$ a measurable function of $x$ and $n$ labeled samples) there exists a distribution of $(X,Y)$ with $L^*=0$ (indeed $Y=f(X)$ for some measurable $f$) such that

$$
\mathbb E\,L(g_n)\ge a_n\qquad\text{for all }n\ge1.
$$

Thus every universally consistent rule converges arbitrarily slowly on some distribution, and nontrivial rates require restricting the class of distributions.

## Depends on

- [No free lunch, averaged over all targets](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/no-free-lunch-averaging-over-targets-on-a-finite/nfl-average.md)
- [Binary learning rule](../../pac-learning/replicable-private-and-universal-learning/learning-rule.md)
- [Learning curve](../../pac-learning/replicable-private-and-universal-learning/learning-curve.md)
- [Realizable distributions for the class of measurable classifiers](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/occam-bound-for-consistent-learners/realizable-family.md)

## Proof depends on

- [No free lunch, averaged over all targets](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/no-free-lunch-averaging-over-targets-on-a-finite/nfl-average.md)
- [Atom masses with a prescribed lower bound on every tail](slow-rate-atom-masses.md)
- [Independent fair bits from a uniform number](uniform-binary-digits.md)
- [Classification errors on unseen atoms](unseen-atom-errors.md)
- [Lower tail of a weighted sum of fair bits](weighted-fair-bits-lower-tail.md)
- [One labeling for all sample sizes](one-labeling-for-all-sample-sizes.md)
- [A measurable target gives a realizable distribution](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/occam-bound-for-consistent-learners/map-graph-mem-realizable-family.md)
- [The optimal error on a realizable distribution is zero](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/occam-bound-for-consistent-learners/optimal-error-eq-zero-of-mem-realizable.md)

## Sources

- L. Devroye, *Any discrimination rule can have an arbitrarily bad probability of error for finite sample size*, IEEE Transactions on Pattern Analysis and Machine Intelligence 4(2) (1982), main theorem. <https://doi.org/10.1109/TPAMI.1982.4767222>
- L. Devroye, L. Györfi and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer, Stochastic Modelling and Applied Probability 31 (1996), Chapter 7 (Theorem 7.2 and its proof). <https://doi.org/10.1007/978-1-4612-0711-5>
- L. Devroye, [*Any Discrimination Rule Can Have an Arbitrarily Bad Probability of Error for Finite Sample Size*](https://luc.devroye.org/Devroye-Any_Discrimination_Rule_Can_Have_an_Arbitrarily_Bad_Probability_of_Error_for_Finite_Sample_Size-1982.pdf), IEEE Transactions on Pattern Analysis and Machine Intelligence 4(2) (1982), Theorem 2, p. 154 (infinitely many sample sizes), and §II, (1), p. 155 (the missing-mass bound).
- L. Devroye, L. Györfi and G. Lugosi, [*A Probabilistic Theory of Pattern Recognition*](https://luc.devroye.org/LucDevroye+LaszloGyorfi+GaborLugosi-AProbabilisticTheoryOfPatternRecognition-10.1007_978-1-4612-0711-5-1996.pdf#page=126), Springer (1996), §7.2, Theorem 7.2, Lemma 7.1 and their proofs, pp. 114–117 (one distribution simultaneously for all sample sizes).
