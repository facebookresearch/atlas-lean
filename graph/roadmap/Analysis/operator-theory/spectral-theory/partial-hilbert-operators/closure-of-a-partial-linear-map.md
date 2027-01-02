# Closure of a partial linear map

Let $R$ be a commutative ring and let $E$ and $F$ be $R$-modules. Give $R$, $E$ and $F$ topologies such that addition and scalar multiplication on each module are continuous. Let $T:D(T)\to F$ be linear on a submodule $D(T)$ of $E$, not necessarily dense.

Take the closure of the graph $\{(x,Tx):x\in D(T)\}$ in the product topology on $E\times F$. If this closed set is the graph of a linear map on a submodule of $E$ with values in $F$, that map is the *closure* $\overline T$ of $T$. Otherwise the convention is $\overline T=T$.

## Sources

- Pinned Mathlib: [the graph condition for closability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/LinearPMap.lean#L65-L67 "LinearPMap.IsClosable") and [the closure, including the nonclosable case](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/LinearPMap.lean#L90-L94 "LinearPMap.closure").
