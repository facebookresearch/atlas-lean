# Calibration within groups implies predictive parity for binary scores

Let $Y$ be a binary label and let the score itself be the binary prediction
$\hat Y$, both taking values in $\{0,1\}$. Let $A$ be a group attribute jointly
distributed with them, taking values in a finite set $G$ with $\Pr(A=a)>0$
for each $a\in G$.

Suppose the score is calibrated within groups: for each $s\in\{0,1\}$ and
$a\in G$ with $\Pr(\hat Y=s,A=a)>0$,

$$
\Pr(Y=1\mid \hat Y=s,A=a)=s.
$$

Then $\hat Y$ satisfies predictive parity. The conclusion compares positive
predictive values only for groups $a$ with $\Pr(\hat Y=1,A=a)>0$. These
positive-mass restrictions are those of calibration within groups and of the
predictive parity page; the sources state the implication without treating
events of probability zero.

## Depends on

- [Group fairness criteria for scores and classifiers](../group-fairness-criteria-for-scores-and-classifiers.md)
- [Predictive parity](predictive-parity.md)
- [Positive predictive value](../positive-predictive-value.md)

## Proof depends on

None.

## Sources

- S. Barocas, M. Hardt and A. Narayanan, *Fairness and Machine Learning: Limitations and Opportunities*, online edition of the MIT Press 2023 book (fairmlbook.org, page dated 13 December 2023), chapter 3, [Calibration and sufficiency](https://fairmlbook.org/classification.html#calibration-and-sufficiency), Fact 1, and [Sufficiency](https://fairmlbook.org/classification.html#sufficiency), binary case after Definition 3: calibration by group and the positive-prediction comparison it implies.
- J. Kleinberg, S. Mullainathan and M. Raghavan, *Inherent Trade-Offs in the Fair Determination of Risk Scores*, [ITCS 2017](https://drops.dagstuhl.de/storage/00lipics/lipics-vol067-itcs2017/LIPIcs.ITCS.2017.43/LIPIcs.ITCS.2017.43.pdf), p. 43:5, condition (A): calibration at the stated bin value.
- A. Chouldechova, *Fair prediction with disparate impact: A study of bias in recidivism prediction instruments*, [arXiv:1703.00056v1](https://arxiv.org/pdf/1703.00056v1), §2.1, pp. 3–4, (2.1), (2.2) and the remark after Definition 2: the binary implication under equality across groups at each score, without requiring equality to the score itself.
