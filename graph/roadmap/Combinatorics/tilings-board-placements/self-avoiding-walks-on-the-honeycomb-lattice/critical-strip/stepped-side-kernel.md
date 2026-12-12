# Critical honeycomb stepped-strip side kernel

In the stepped strip with $N\ge1$ full rows and the extra row at nonnegative
columns, define $S_N(i)$ for $i\in\mathbb Z$ as the real sum of $\rho^{\ell}$
over vertex-simple walks from $U_{i,0}$ to $U_{0,N}$ inside that domain.
Here $\rho=(2+\sqrt{2})^{-1/2}$ and $\ell$ counts all listed vertices.
The endpoint is the up vertex incident to the exposed side edge, not a
vertex on the straight top boundary selected by summing over top endpoints.
Take a nonsummable real sum to be zero.

## Depends on

- [Stepped honeycomb strip](stepped-domain.md)
- [Critical activity](../critical-activity.md)

## Sources

- [Stepped side weight and side kernel](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/SidePaths.lean#L78-L84)
- [Interior endpoint of the side port](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/PhysicalPorts.lean#L113-L119)
- [Verification of the named Lean solution](../../../../../sources/critical-honeycomb-strip-evidence.md)
