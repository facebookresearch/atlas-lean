# Error-rate balance and equalized odds

Let $Y\in\{0,1\}$ be the label, $\hat Y\in\{0,1\}$ the prediction, and $A$ a group attribute with finite support $G$.
Compare false-positive rates only across groups $a\in G$ with $\Pr(Y=0\mid A=a)>0$ and false-negative rates
only across groups $a\in G$ with $\Pr(Y=1\mid A=a)>0$.

If the classifier satisfies error-rate balance, it satisfies equalized odds, meaning that $\hat Y$ and $A$
are conditionally independent given $Y$. Conversely, if the classifier satisfies equalized odds, it satisfies
error-rate balance.

## Depends on

- [Group fairness criteria for scores and classifiers](group-fairness-criteria-for-scores-and-classifiers.md)
- [Error-rate balance](error-rate-balance.md)

## Proof depends on

None.

## Sources

- [Predictive parity, error-rate balance and their relations](README.md#sources-for-predictive-parity-error-rate-balance-and-their-relations)
