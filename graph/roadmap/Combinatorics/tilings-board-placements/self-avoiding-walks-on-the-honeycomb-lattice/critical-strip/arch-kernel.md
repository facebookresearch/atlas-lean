# Critical honeycomb strip arch kernel

For a nonnegative integer $N$, take rows $0\le j<N$ of the honeycomb lattice.
Its vertices are $U_{i,j}$ and $D_{i,j}$, where $i\in\mathbb Z$; the neighbors
of $U_{i,j}$ are $D_{i,j}$, $D_{i-1,j}$ and $D_{i,j-1}$ whenever present.
Set $\rho=(2+\sqrt{2})^{-1/2}$. For $k\in\mathbb Z$ let $K_N(k)$ be the real
sum of $\rho^{\ell}$ over walks from $U_{0,0}$ to $U_{k,0}$ entirely in the
strip, with no repeated vertex and with $\ell$ the number of listed vertices,
including the endpoints. Set $K_N(0)=0$, so the one-vertex return is excluded.
The empty strip contributes zero; real sums are taken to be zero if the
series is not summable.

## Depends on

- [Honeycomb adjacency](../adjacent.md)
- [Origin of the honeycomb lattice](../origin.md)
- [Critical activity](../critical-activity.md)

## Sources

- [Lattice, arch weights, and arch kernel](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/Basic.lean#L14-L48)
- [Verification of the named Lean solution](../../../../../sources/critical-honeycomb-strip-evidence.md)
