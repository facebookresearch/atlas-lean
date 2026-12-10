# Closedness of a partial linear map

Let $R$ be a commutative ring and let $E,F$ be additive commutative $R$-modules equipped with topologies. A linear map $T:D(T)\to F$ on a submodule of $E$ is closed when its graph

$$\{(x,Tx):x\in D(T)\}\subseteq E\times F$$

is closed in the product topology. The domain need not be dense. For Hilbert spaces, this is the closedness of the operator graph with its original product topology.

## Implementation

`LinearPMap.IsClosed` in `Mathlib.Topology.Algebra.Module.LinearPMap`.

## Sources

- Pinned Mathlib: [closedness of a partial linear map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/LinearPMap.lean#L59 "LinearPMap.IsClosed").
