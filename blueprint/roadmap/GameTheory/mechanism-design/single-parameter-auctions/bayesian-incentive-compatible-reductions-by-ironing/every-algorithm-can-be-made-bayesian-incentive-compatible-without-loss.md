# Every algorithm can be made Bayesian incentive compatible without loss

In the ideal model, with general costs, every algorithm $A$ yields an algorithm $\bar A$, the [ironed algorithm](ironing-an-allocation-rule-by-resampling.md), that is monotone for $F$ and has Bayesian welfare at least that of $A$; with the payments of [Myerson's characterization](../../myerson-s-lemma-and-revenue-equivalence/is-incentive-compatible-on-iff.md), applied to interim allocation rules, $\bar A$ is Bayesian incentive compatible. In particular every Bayesian $\beta$-approximation algorithm yields a Bayesian incentive compatible Bayesian $\beta$-approximation.

## Proof sketch

Monotonicity is [the first lemma](the-ironed-algorithm-is-monotone.md) and the welfare bound is [the second](ironing-by-resampling-does-not-lower-welfare.md); a monotone interim allocation rule together with the Myerson payment formula is Bayesian incentive compatible.

## Depends on

- [Ironing an allocation rule by resampling](ironing-an-allocation-rule-by-resampling.md)
- [Myerson's lemma](../../myerson-s-lemma-and-revenue-equivalence/is-incentive-compatible-on-iff.md)
- [Bayesian single-parameter algorithm design](bayesian-single-parameter-algorithm-design.md)

## Proof depends on

- [The ironed algorithm is monotone](the-ironed-algorithm-is-monotone.md)
- [Ironing by resampling does not lower welfare](ironing-by-resampling-does-not-lower-welfare.md)

## Sources

- Jason D. Hartline and Brendan Lucier, "Bayesian Algorithmic Mechanism Design", Proceedings of the 42nd ACM Symposium on Theory of Computing (STOC 2010), 301–310, doi:10.1145/1806689.1806732, Section 2, Theorem 2.1, and Section 3, Theorem 3.1 and Corollary 3.2 (pp. 303–304).
