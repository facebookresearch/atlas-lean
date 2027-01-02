# Calibration within groups implies predictive parity

Let $Y\in\{0,1\}$ be the label, $\hat Y\in\{0,1\}$ the prediction, and $A$ a group attribute with finite support $G$.
Suppose the binary classifier is calibrated within groups, so that
$\Pr(Y=1\mid \hat Y=s,A=a)=s$ for every $s\in\{0,1\}$ and $a\in G$ with $\Pr(\hat Y=s,A=a)>0$.

Then the classifier satisfies predictive parity. The comparison of positive predictive values includes
only groups $a\in G$ with $\Pr(\hat Y=1\mid A=a)>0$. The sources state the implication without treating events of probability zero.

## Depends on

- [Group fairness criteria for scores and classifiers](group-fairness-criteria-for-scores-and-classifiers.md)
- [Predictive parity](predictive-parity.md)
- [Positive predictive value](positive-predictive-value.md)

## Proof depends on

None.

## Sources

- [Predictive parity, error-rate balance and their relations](README.md#sources-for-predictive-parity-error-rate-balance-and-their-relations)
- S. Barocas, M. Hardt and A. Narayanan, *Fairness and Machine Learning: Limitations and Opportunities*, online edition of the MIT Press 2023 book (fairmlbook.org, page dated 13 December 2023), chapter 3, [Calibration and sufficiency](https://fairmlbook.org/classification.html#calibration-and-sufficiency), Fact 1: calibration by group, $\Pr(Y=1\mid R=r,A=a)=r$, implies sufficiency; and [Sufficiency](https://fairmlbook.org/classification.html#sufficiency), binary case after Definition 3: for a binary predictor, sufficiency is parity of the positive and negative predictive values across groups.
