# Error-rate balance

Let $Y$ be a binary label, $\hat Y$ a binary prediction, and $A$ a group attribute with finite support $G$.
Use $1$ for the positive class and $0$ for the negative class.

The classifier satisfies **error-rate balance** exactly when both of the following hold.

- The false-positive rate $\Pr(\hat Y=1\mid Y=0,A=a)$ is the same across all groups $a\in G$ with
  $\Pr(Y=0\mid A=a)>0$.
- The false-negative rate $\Pr(\hat Y=0\mid Y=1,A=a)$ is the same across all groups $a\in G$ with
  $\Pr(Y=1\mid A=a)>0$.

Each comparison uses its own set of groups. If fewer than two groups qualify for a rate, there is no
comparison to make for that rate.

Restricting each comparison to groups where its conditioning event has positive probability is this page's
convention: the sources state the comparisons without treating conditioning events of probability zero. The value $0$
that the rate pages assign in that case is not used.

## Depends on

- [Group fairness criteria for scores and classifiers](group-fairness-criteria-for-scores-and-classifiers.md)
- [False-positive rate](false-positive-rate.md)
- [False-negative rate](false-negative-rate.md)

## Proof depends on

None.

## Related topics

- [Predictive parity versus error-rate balance](predictive-parity-versus-error-rate-balance.md)

## Sources

- [Predictive parity, error-rate balance and their relations](README.md#sources-for-predictive-parity-error-rate-balance-and-their-relations)
- S. Barocas, M. Hardt and A. Narayanan, *Fairness and Machine Learning: Limitations and Opportunities*, online edition of the MIT Press 2023 book (fairmlbook.org, page dated 13 December 2023), chapter 3, [Separation](https://fairmlbook.org/classification.html#separation), binary case after Definition 2: pairwise equality of the two error rates across groups.
- C. M. Grinstead and J. L. Snell, [*Introduction to Probability*](https://math.dartmouth.edu/~prob/prob/prob.pdf), CHANCE Project version of 4 July 2006, §4.1, p. 134: the positive-probability requirement for conditioning.
