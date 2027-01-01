# Error-rate balance and equalized odds

Let $Y\in\{0,1\}$ be the label, $\hat Y\in\{0,1\}$ the prediction, and $A$ a group attribute with finite support $G$.
Compare false-positive rates only across groups $a\in G$ with $\Pr(Y=0\mid A=a)>0$ and false-negative rates
only across groups $a\in G$ with $\Pr(Y=1\mid A=a)>0$.

If the classifier satisfies error-rate balance, it satisfies equalized odds, meaning that $\hat Y$ and $A$
are conditionally independent given $Y$. Conversely, if the classifier satisfies equalized odds, it satisfies
error-rate balance.

A label of probability zero imposes no condition on either side. These restrictions are the convention of the
error-rate balance page; the sources state the equivalence without treating events of probability zero.

## Depends on

- [Group fairness criteria for scores and classifiers](group-fairness-criteria-for-scores-and-classifiers.md)
- [Error-rate balance](error-rate-balance.md)
- [False-positive rate](false-positive-rate.md)
- [False-negative rate](false-negative-rate.md)
- [Conditional independence given a discrete variable](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md), for the event $\{\hat Y=1\}$ and group attribute $A$ given $Y$

## Proof depends on

None.

## Sources

- [Predictive parity, error-rate balance and their relations](README.md#sources-for-predictive-parity-error-rate-balance-and-their-relations)
- S. Barocas, M. Hardt and A. Narayanan, *Fairness and Machine Learning: Limitations and Opportunities*, online edition of the MIT Press 2023 book (fairmlbook.org, page dated 13 December 2023), chapter 3, [Separation](https://fairmlbook.org/classification.html#separation), Definition 2 and the binary reformulation: the equivalence for all pairs of groups, including the conversion from true-positive to false-negative rates.
- C. M. Grinstead and J. L. Snell, [*Introduction to Probability*](https://math.dartmouth.edu/~prob/prob/prob.pdf), CHANCE Project version of 4 July 2006, §4.1, pp. 134 and 139–140, Definition 4.1 and Theorem 4.1: conditioning on events of positive probability and independence for null events.
