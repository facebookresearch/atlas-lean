# Error and cost from confusion counts

Fix a rule $h$ with outputs in $\{0,1\}$ and a labelled sample $(x_k,y_k)_{k=1}^n$ with $n>0$ and $y_k\in\{0,1\}$. Let $N_{ij}$ count records with **true label** $i$ and **decision** $j$. If correct decisions cost zero, a false positive costs $a\ge 0$ and a false negative costs $b\ge 0$, the sample error rate and mean decision loss are respectively

$$
\widehat e=\frac{N_{01}+N_{10}}{n},\qquad
\widehat R=\frac{aN_{01}+bN_{10}}{n}.
$$

## Why the weights go on these cells

Partition the sample by the pair $(y_k,h(x_k))$. Only the two off-diagonal cells contribute to either sum. Each of their records contributes one error. The cost table indexes decision first, so each false positive counted in $N_{01}$ costs $C_{10}=a$, while each false negative counted in $N_{10}$ costs $C_{01}=b$. No independence assumption is needed for these counting identities. Testing a rule on fresh observations is what makes the counts useful for estimating its future performance.

## Depends on

- [Empirical risk](../../generalization-and-concentration-bounds/rademacher-and-margin-bounds/empirical-risk.md)
- [The 0-1 loss](zero-one-loss.md)
- [Binary cost (decision, truth)](../../../../Probability/bayesian-statistics/decision-theory/binary-unequal-cost-bayes-adapter/binary-cost.md)

## Proof depends on

- [Empirical risk](../../generalization-and-concentration-bounds/rademacher-and-margin-bounds/empirical-risk.md)
- [The 0-1 loss](zero-one-loss.md)
- [Binary cost (decision, truth)](../../../../Probability/bayesian-statistics/decision-theory/binary-unequal-cost-bayes-adapter/binary-cost.md)
- [The empirical 0-1 risk is the miscount over the sample size](../../pac-and-query-learning/risk-of-the-0-1-loss/empirical-risk-zero-one-loss-eq-miscount.md)

## Sources

- Phil Chodrow, *Decision Theory in Classification*, [“Cost in Decision Making,” definitions 8.1–8.3](https://www.philchodrow.prof/ml-notes-update/chapters/12-decision-theory.html#cost-in-decision-making): count matrix, cost matrix and their normalized entrywise product. Here “mean” refers to the observed sample, not to a population expectation.
- Moritz Hardt and Benjamin Recht, *Patterns, Predictions, and Actions* (2022), [“Generalization gap”](https://mlstory.org/generalization.html#generalization-gap): population risk and the empirical average of a per-example loss.
