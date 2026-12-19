# Error-rate balance is equivalent to equalized odds for binary predictions

Let the true label $Y$ and the prediction $\hat Y$ take values in $\{0,1\}$.
Let $A$ be a group attribute jointly distributed with them, taking values in a
finite set $G$ with $\Pr(A=a)>0$ for each $a\in G$.

The classifier satisfies error-rate balance if and only if it satisfies
equalized odds: $\hat Y$ and $A$ are conditionally independent given $Y$.
For each $y\in\{0,1\}$, compare the error probabilities
$\Pr(\hat Y\ne y\mid Y=y,A=a)$ only among groups $a$ with $\Pr(Y=y,A=a)>0$.
A label of probability zero imposes no condition on either side. These
restrictions are the convention of the error-rate balance page; the sources
state the equivalence without treating events of probability zero.

## Depends on

- [Error-rate balance](error-rate-balance.md)
- [False-positive rate](../false-positive-rate.md)
- [False-negative rate](../false-negative-rate.md)
- [Group fairness criteria for scores and classifiers](../group-fairness-criteria-for-scores-and-classifiers.md)
- [Conditional independence given a discrete variable](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md), for the event $\{\hat Y=1\}$ and group attribute $A$ given $Y$.

## Proof depends on

None.

## Related topics

- [Calibration within groups implies predictive parity for binary scores](calibration-implies-predictive-parity.md)
- [Predictive parity versus error-rate balance](../predictive-parity-versus-error-rate-balance.md)

## Sources

- S. Barocas, M. Hardt and A. Narayanan, *Fairness and Machine Learning: Limitations and Opportunities*, online edition of the MIT Press 2023 book (fairmlbook.org, page dated 13 December 2023), [chapter 3, Separation](https://fairmlbook.org/classification.html#separation), Definition 2 and the binary reformulation: the equivalence for all pairs of groups, including the conversion from true-positive to false-negative rates.
- M. Hardt, E. Price and N. Srebro, *Equality of Opportunity in Supervised Learning*, [NeurIPS 2016](https://papers.nips.cc/paper_files/paper/2016/file/6a9659feb1216f14f7384ba499518b38-Paper.pdf), §2, pp. 2–3, Definition 2.1 and (2.1): conditional independence and the two-group rate comparison.
- C. M. Grinstead and J. L. Snell, [*Introduction to Probability*](https://math.dartmouth.edu/~prob/prob/prob.pdf), CHANCE Project version of 4 July 2006, §4.1, pp. 134 and 139–140, Definition 4.1 and Theorem 4.1: conditioning on events of positive probability and independence for null events.
