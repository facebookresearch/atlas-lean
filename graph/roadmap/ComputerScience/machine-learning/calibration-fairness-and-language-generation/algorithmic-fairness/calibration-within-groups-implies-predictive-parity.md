# Calibration within groups implies predictive parity

Let $Y\in\{0,1\}$ be the label, $\hat Y\in\{0,1\}$ the prediction, and $A$ a group attribute with finite support $G$.
Suppose the binary classifier is calibrated within groups, so that
$\Pr(Y=1\mid \hat Y=s,A=a)=s$ for every $s\in\{0,1\}$ and $a\in G$ with $\Pr(\hat Y=s,A=a)>0$.

Then the classifier satisfies predictive parity. The comparison of positive predictive values includes
only groups $a\in G$ with $\Pr(\hat Y=1\mid A=a)>0$.

## Depends on

- [Group fairness criteria for scores and classifiers](group-fairness-criteria-for-scores-and-classifiers.md)
- [Predictive parity](predictive-parity.md)

## Proof depends on

None.

## Sources

- [Predictive parity, error-rate balance and their relations](README.md#sources-for-predictive-parity-error-rate-balance-and-their-relations)
