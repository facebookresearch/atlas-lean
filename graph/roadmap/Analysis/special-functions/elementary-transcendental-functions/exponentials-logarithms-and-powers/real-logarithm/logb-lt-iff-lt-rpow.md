# A logarithm to a base above one lies below a number exactly when the argument lies below the power

For real numbers $b > 1$, $x > 0$ and $y$,

$$\log_b x < y \iff x < b^y,$$

where $\log_b$ is the [logarithm to the base](../real-logarithms-to-an-arbitrary-base/change-of-base-with-a-total-real-logarithm.md) $b$ and $b^y$ the real power.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Real.logb_lt_iff_lt_rpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Base.lean#L213 "Real.logb_lt_iff_lt_rpow").
