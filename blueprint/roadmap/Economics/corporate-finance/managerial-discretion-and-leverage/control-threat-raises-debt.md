# The threat of a control challenge raises the manager's debt

In the [model of an empire-building manager](empire-building-manager-and-debt-model.md), with current state $x$, control challenges can be precluded only if

$$
v^\phi_{(\delta)}(x, s^*_{(\delta)}) \ge v^0_{(1)}(x, s^*_{(1)}) - C.
$$

When this holds, the coupon selected in the model is as follows.

1. If $v^\phi_{(\delta)}(x, s^m_{(\delta)}) \ge v^0_{(1)}(x, s^*_{(1)}) - C$, the manager selects $s^m_{(\delta)}$.
2. If $v^\phi_{(\delta)}(x, s^m_{(\delta)}) < v^0_{(1)}(x, s^*_{(1)}) - C$, there is a coupon $s$ with $s^m_{(\delta)} < s \le s^*_{(\delta)}$ and $v^\phi_{(\delta)}(x, s) \ge v^0_{(1)}(x, s^*_{(1)}) - C$, so the threat raises the debt the manager selects.

In case 2, if firm value is monotonic in $s$ between $s^m_{(\delta)}$ and $s^*_{(\delta)}$, the source defines the coupon selected in the model as

$$
s^A_{(\delta)} = \inf\bigl\{s : s^m_{(\delta)} \le s \le s^*_{(\delta)},\ v^\phi_{(\delta)}(x, s) \ge v^0_{(1)}(x, s^*_{(1)}) - C\bigr\}.
$$

## Depends on

- [Empire-building manager and debt in a contingent-claims model](empire-building-manager-and-debt-model.md)

## Proof depends on

No page of this wiki. The claims follow from the definitions: $v^\phi_{(\delta)}(x, s) \le v^\phi_{(\delta)}(x, s^*_{(\delta)})$ for every $s$ gives the necessary condition; in case 1 the manager's preferred coupon precludes a challenge; in case 2 the coupon $s^*_{(\delta)}$ itself satisfies the preclusion inequality and exceeds $s^m_{(\delta)}$.

## Sources

- E. Morellec, "Can Managerial Discretion Explain Observed Leverage Ratios?", *Review of Financial Studies* 17(1):257–294, 2004, [doi:10.1093/rfs/hhg036](https://doi.org/10.1093/rfs/hhg036), Proposition 1 (equations (17)–(18)), with footnote 16 on $s^m_{(\delta)} \le s^*_{(\delta)}$; read from the published typeset article in the EPFL repository.
