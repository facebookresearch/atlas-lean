# Stepped honeycomb strip at column zero

For an integer $N\ge1$, take both types of honeycomb vertex $U_{x,j},D_{x,j}$
at every integer column $x$ and row $0\le j<N$. Adjoin $U_{x,N}$ and $D_{x,N}$
only at integer columns $x\ge0$. Keep precisely the honeycomb edges whose
endpoints belong to this vertex set. The side port is on the boundary
half-edge from $U_{0,N}$ toward the absent neighbor $D_{-1,N}$.

## Depends on

- [Honeycomb adjacency](../adjacent.md)

## Sources

- [Stepped domain at position zero](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/ScalarBridge.lean#L368-L376)
- [Side-port correspondence](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/PhysicalPorts.lean#L73-L105)
- [Verification of the named Lean solution](../../../../../sources/critical-honeycomb-strip-evidence.md)
