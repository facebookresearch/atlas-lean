# Predictive parity

Let $Y$ be the true label, $\hat Y$ the prediction and $A$ the group attribute,
all jointly distributed. Both $Y$ and $\hat Y$ take values in $\{0,1\}$.
The attribute $A$ takes values in a finite set $G$ with $\Pr(A=a)>0$ for each $a\in G$.

The classifier satisfies **predictive parity** if, for every pair $a,b\in G$
with $\Pr(\hat Y=1,A=a)>0$ and $\Pr(\hat Y=1,A=b)>0$, the positive predictive
values agree:

$$
\Pr(Y=1\mid \hat Y=1,A=a)=\Pr(Y=1\mid \hat Y=1,A=b).
$$

A group with no positive predictions takes no part in the comparison. If at
most one group has positive mass among predicted positives, there is no
restriction. Restricting the comparison to groups of positive mass is this
page's convention: the sources state the comparison without treating groups of
mass zero, and a conditional probability is defined only given an event of
positive probability. The value $0$ that the positive predictive value page
assigns in that case is not used.

## Depends on

- [Positive predictive value](../positive-predictive-value.md)

## Proof depends on

None.

## Related topics

- [Group fairness criteria for scores and classifiers](../group-fairness-criteria-for-scores-and-classifiers.md): background on the broader criteria this comparison belongs to.

## Sources

- A. Chouldechova, *Fair prediction with disparate impact: A study of bias in recidivism prediction instruments*, [arXiv:1703.00056v1](https://arxiv.org/pdf/1703.00056v1), §2.1, p. 4, Definition 2, (2.2) and the following paragraph: the two-group comparison for the binary decision.
- S. Barocas, M. Hardt and A. Narayanan, *Fairness and Machine Learning: Limitations and Opportunities*, online edition of the MIT Press 2023 book (fairmlbook.org, page dated 13 December 2023), [chapter 3, Sufficiency](https://fairmlbook.org/classification.html#sufficiency), binary case after Definition 3: the positive-prediction part of the pairwise comparisons across groups.
- C. M. Grinstead and J. L. Snell, [*Introduction to Probability*](https://math.dartmouth.edu/~prob/prob/prob.pdf), CHANCE Project version of 4 July 2006, §4.1, p. 134: the positive-probability requirement for conditioning.
