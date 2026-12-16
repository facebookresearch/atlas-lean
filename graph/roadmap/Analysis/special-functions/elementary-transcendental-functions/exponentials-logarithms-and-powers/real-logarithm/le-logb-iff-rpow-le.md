# A number is at most a logarithm to a base above one exactly when the power is at most the argument

For real numbers $b > 1$, $x$ and $y > 0$,

$$x \le \log_b y \iff b^x \le y,$$

where $\log_b$ is the [logarithm to the base](../real-logarithms-to-an-arbitrary-base/change-of-base-with-a-total-real-logarithm.md) $b$ and $b^x$ the real power.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Real.le_logb_iff_rpow_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Base.lean#L216 "Real.le_logb_iff_rpow_le").
