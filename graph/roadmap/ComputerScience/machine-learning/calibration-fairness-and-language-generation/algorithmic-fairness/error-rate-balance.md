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
