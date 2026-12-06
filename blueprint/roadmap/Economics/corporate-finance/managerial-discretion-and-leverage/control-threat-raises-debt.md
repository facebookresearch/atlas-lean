# The threat of a control challenge and the manager's debt

In the [model of an empire-building manager](empire-building-manager-and-debt-model.md), with current state $x$, control challenges can be precluded only if

$$
v^\phi_{(\delta)}(x, s^*_{(\delta)}) \ge v^0_{(1)}(x, s^*_{(1)}) - C.
$$

When this holds, the coupon selected in the model is as follows.

1. If $v^\phi_{(\delta)}(x, s^m_{(\delta)}) \ge v^0_{(1)}(x, s^*_{(1)}) - C$, the manager's preferred coupon $s^m_{(\delta)}$ precludes a challenge and is selected.
2. If $v^\phi_{(\delta)}(x, s^m_{(\delta)}) < v^0_{(1)}(x, s^*_{(1)}) - C$, the value-maximizing coupon $s^*_{(\delta)}$ precludes a challenge and differs from $s^m_{(\delta)}$, and no coupon that precludes a challenge equals $s^m_{(\delta)}$.

Assume moreover that $s^m_{(\delta)} \le s^*_{(\delta)}$. The source presupposes this ordering, writing the interval $(s^m_{(\delta)}, s^*_{(\delta)}]$, and argues it from its claim that the terms of the manager's objective other than firm value decrease in $s$; it is not proved here. Then in case 2 there is a coupon $s$ with $s^m_{(\delta)} < s \le s^*_{(\delta)}$ and $v^\phi_{(\delta)}(x, s) \ge v^0_{(1)}(x, s^*_{(1)}) - C$. If firm value is monotonic in $s$ between $s^m_{(\delta)}$ and $s^*_{(\delta)}$, the source defines the coupon selected in the model as

$$
s^A_{(\delta)} = \inf\bigl\{s : s^m_{(\delta)} \le s \le s^*_{(\delta)},\ v^\phi_{(\delta)}(x, s) \ge v^0_{(1)}(x, s^*_{(1)}) - C\bigr\}.
$$

If in addition $v^\phi_{(\delta)}(x, \cdot)$ is continuous on $[s^m_{(\delta)}, s^*_{(\delta)}]$, then $v^\phi_{(\delta)}(x, s^A_{(\delta)}) \ge v^0_{(1)}(x, s^*_{(1)}) - C$ and $s^A_{(\delta)} > s^m_{(\delta)}$: the threat of a control challenge raises the selected coupon above the manager's preferred one.

## Depends on

- [Empire-building manager and debt in a contingent-claims model](empire-building-manager-and-debt-model.md)

## Proof depends on

No page of this wiki. Write $T = v^0_{(1)}(x, s^*_{(1)}) - C$ and $v(s) = v^\phi_{(\delta)}(x, s)$. Since $s^*_{(\delta)}$ maximizes firm value, $v(s) \le v(s^*_{(\delta)})$ for every $s$, so a coupon precluding a challenge exists only if $v(s^*_{(\delta)}) \ge T$. In case 1 the manager's preferred coupon precludes a challenge, and the selection rule of the model selects it. In case 2, $v(s^m_{(\delta)}) < T \le v(s^*_{(\delta)})$, so $s^*_{(\delta)}$ precludes a challenge and $s^*_{(\delta)} \ne s^m_{(\delta)}$; every precluding coupon $s$ has $v(s) \ge T > v(s^m_{(\delta)})$, so $s \ne s^m_{(\delta)}$. With $s^m_{(\delta)} \le s^*_{(\delta)}$ and $s^m_{(\delta)} \ne s^*_{(\delta)}$ we get $s^m_{(\delta)} < s^*_{(\delta)}$, and $s = s^*_{(\delta)}$ is a coupon of the stated kind. If $v$ is continuous on $[s^m_{(\delta)}, s^*_{(\delta)}]$, the set $\{s \in [s^m_{(\delta)}, s^*_{(\delta)}] : v(s) \ge T\}$ is closed and contains $s^*_{(\delta)}$, so it contains its infimum $s^A_{(\delta)}$; then $v(s^A_{(\delta)}) \ge T > v(s^m_{(\delta)})$ gives $s^A_{(\delta)} \ne s^m_{(\delta)}$, and $s^A_{(\delta)} \ge s^m_{(\delta)}$ gives $s^A_{(\delta)} > s^m_{(\delta)}$.

## Sources

- E. Morellec, "Can Managerial Discretion Explain Observed Leverage Ratios?", *Review of Financial Studies* 17(1):257–294, 2004, [doi:10.1093/rfs/hhg036](https://doi.org/10.1093/rfs/hhg036), Proposition 1 (equations (17)–(18)), with the argument on page 268 for $s^m_{(\delta)} \le s^*_{(\delta)}$; read from the published typeset article in the EPFL repository.
