# Nonnegativity of the GPS M-step update

For all real $\alpha$ and $N$ and every event $j$, the [M-step update](m-step.md) satisfies $\hat\pi_j \ge 0$.

## Remarks

In general, in a group with zero equipped with a partial order in which left multiplication by any nonnegative element reflects strict inequalities (for $0 \le t$, $t x < t y$ implies $x < y$), with the convention $a / 0 = 0$, if $0 \le a$ and $0 \le b$, then $0 \le a / b$.

## Sources

- Mathlib, [`div_nonneg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/GroupWithZero/Basic.lean#L894 "div_nonneg"), for the remark.
