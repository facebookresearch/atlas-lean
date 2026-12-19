# Critical side mass bounded by straight-strip bridge masses

For an integer $N\ge1$, let $S_N(i)$ be the critical side kernel in the
stepped strip at column zero and write $T_N=\sum_{i\in\mathbb Z}S_N(i)$.
Let $B_N$ and $B_{N+1}$ be the critical bridge masses in the two straight
strips. With $\rho=(2+\sqrt{2})^{-1/2}$,

$$
\rho B_N\le T_N,\qquad \rho T_N\le B_{N+1}.
$$

## Depends on

- [Stepped-strip side kernel](stepped-side-kernel.md)
- [Total strip bridge mass](../strip-mass.md)
- [Critical activity](../critical-activity.md)

## Proof depends on

- [Critical strip summability](strip-sums-finite.md)

## Sources

- [Injection from side paths into taller bridges](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/SidePaths.lean#L143-L175)
- [Injection from shorter bridges into side paths](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/SidePaths.lean#L221-L240)
- [Verification of the named Lean solution](../../../../../sources/critical-honeycomb-strip-evidence.md)
