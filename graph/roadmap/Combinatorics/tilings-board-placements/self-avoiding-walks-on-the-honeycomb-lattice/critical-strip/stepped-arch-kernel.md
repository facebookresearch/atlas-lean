# Critical honeycomb stepped-strip arch kernel

In the stepped honeycomb strip with $N\ge1$ full rows and the extra row at
nonnegative columns, let $H_N(i,j)$ for $i,j\in\mathbb Z$ with $i\ne j$ be
the real sum of $\rho^{\ell}$ over vertex-simple walks from $U_{i,0}$ to
$U_{j,0}$ entirely in that domain. Here $\ell$ counts all listed vertices
and $\rho=(2+\sqrt{2})^{-1/2}$. Set $H_N(i,i)=0$. Take a nonsummable real
sum to be zero.

## Depends on

- [Stepped honeycomb strip](stepped-domain.md)
- [Critical activity](../critical-activity.md)

## Sources

- [Distinct-endpoint arch weight](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/ScalarBridge.lean#L246-L249)
- [Stepped domain and arch kernel, with step position specialized to zero](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/ScalarBridge.lean#L368-L376)
- [Verification of the named Lean solution](../../../../../sources/critical-honeycomb-strip-evidence.md)
