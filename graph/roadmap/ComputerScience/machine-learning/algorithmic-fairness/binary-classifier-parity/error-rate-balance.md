# Error-rate balance

Let $Y$ be the true label and $\hat Y$ the prediction, both in $\{0,1\}$.
Let $A$ be a group attribute jointly distributed with them, taking values in a
finite set $G$ with $\Pr(A=a)>0$ for each $a\in G$.

The classifier satisfies **error-rate balance** if both of the following hold:

- The false-positive rates agree for every pair $a,b\in G$ with $\Pr(Y=0,A=a)>0$ and $\Pr(Y=0,A=b)>0$:

    $$
    \Pr(\hat Y=1\mid Y=0,A=a)=\Pr(\hat Y=1\mid Y=0,A=b).
    $$

- The false-negative rates agree for every pair $a,b\in G$ with $\Pr(Y=1,A=a)>0$ and $\Pr(Y=1,A=b)>0$:

    $$
    \Pr(\hat Y=0\mid Y=1,A=a)=\Pr(\hat Y=0\mid Y=1,A=b).
    $$

Each comparison uses its own set of groups. If fewer than two groups have
positive mass for a given label, that label imposes no restriction.
Restricting each comparison to groups where its conditioning event has positive
probability is this page's convention: the sources state the comparisons
without treating conditioning events of probability zero, and a conditional
probability is defined only given an event of positive probability. The value
$0$ that the rate pages assign in that case is not used.

## Depends on

- [False-positive rate](../false-positive-rate.md)
- [False-negative rate](../false-negative-rate.md)

## Proof depends on

None.

## Related topics

- [Group fairness criteria for scores and classifiers](../group-fairness-criteria-for-scores-and-classifiers.md): background on the broader criteria this comparison belongs to.

## Sources

- A. Chouldechova, *Fair prediction with disparate impact: A study of bias in recidivism prediction instruments*, [arXiv:1703.00056v1](https://arxiv.org/pdf/1703.00056v1), §2.1, p. 4, Definition 3, (2.3) and (2.4): the two error rates for the binary decision.
- S. Barocas, M. Hardt and A. Narayanan, *Fairness and Machine Learning: Limitations and Opportunities*, online edition of the MIT Press 2023 book (fairmlbook.org, page dated 13 December 2023), [chapter 3, Separation](https://fairmlbook.org/classification.html#separation), binary case after Definition 2: pairwise equality of the two error rates across groups.
- C. M. Grinstead and J. L. Snell, [*Introduction to Probability*](https://math.dartmouth.edu/~prob/prob/prob.pdf), CHANCE Project version of 4 July 2006, §4.1, p. 134: the positive-probability requirement for conditioning.
