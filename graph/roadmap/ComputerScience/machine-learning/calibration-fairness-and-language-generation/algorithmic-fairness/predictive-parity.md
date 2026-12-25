# Predictive parity

Let $Y$ be a binary label, $\hat Y$ a binary prediction, and $A$ a group attribute with finite support $G$.
Use $1$ for the positive class and $0$ for the negative class.

The classifier satisfies **predictive parity** exactly when the positive predictive value
$\Pr(Y=1\mid \hat Y=1,A=a)$ is the same across all groups $a\in G$ with
$\Pr(\hat Y=1\mid A=a)>0$. If fewer than two groups qualify, there is no comparison to make.

## Depends on

- [Group fairness criteria for scores and classifiers](group-fairness-criteria-for-scores-and-classifiers.md)
- [Positive predictive value](positive-predictive-value.md)

## Proof depends on

None.

## Related topics

- [Predictive parity versus error-rate balance](predictive-parity-versus-error-rate-balance.md)

## Sources

- [Predictive parity, error-rate balance and their relations](README.md#sources-for-predictive-parity-error-rate-balance-and-their-relations)
