# Predictive parity

Let $Y$ be a binary label, $\hat Y$ a binary prediction, and $A$ a group attribute with finite support $G$.
Use $1$ for the positive class and $0$ for the negative class.

The classifier satisfies **predictive parity** exactly when the positive predictive value
$\Pr(Y=1\mid \hat Y=1,A=a)$ is the same across all groups $a\in G$ with
$\Pr(\hat Y=1\mid A=a)>0$. If fewer than two groups qualify, there is no comparison to make.

Restricting the comparison to these groups is this page's convention: the sources state the comparison without
treating groups of mass zero. The value $0$ that the positive predictive value page assigns in that case is not used.

## Depends on

- [Group fairness criteria for scores and classifiers](group-fairness-criteria-for-scores-and-classifiers.md)
- [Positive predictive value](positive-predictive-value.md)

## Proof depends on

None.

## Related topics

- [Predictive parity versus error-rate balance](predictive-parity-versus-error-rate-balance.md)

## Sources

- [Predictive parity, error-rate balance and their relations](README.md#sources-for-predictive-parity-error-rate-balance-and-their-relations)
- S. Barocas, M. Hardt and A. Narayanan, *Fairness and Machine Learning: Limitations and Opportunities*, online edition of the MIT Press 2023 book (fairmlbook.org, page dated 13 December 2023), chapter 3, [Sufficiency](https://fairmlbook.org/classification.html#sufficiency), binary case after Definition 3: the positive-prediction part of the pairwise comparisons across groups.
- C. M. Grinstead and J. L. Snell, [*Introduction to Probability*](https://math.dartmouth.edu/~prob/prob/prob.pdf), CHANCE Project version of 4 July 2006, §4.1, p. 134: the positive-probability requirement for conditioning.
