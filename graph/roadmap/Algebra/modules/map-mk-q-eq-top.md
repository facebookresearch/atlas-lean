# When a submodule maps onto a quotient module

Let $R$ be a ring with identity, not necessarily commutative, and let $M$ be a left $R$-module. Let $P$ and $Q$ be [submodules](submodule.md) of $M$, and let $\pi:M\to M/P$ be the projection onto the [quotient module](quotient-module.md), given by $x\mapsto x+P$.

Then

$$
\pi(Q)=M/P\quad\Longleftrightarrow\quad P+Q=M,
$$

where $P+Q=\{u+v:u\in P,\ v\in Q\}$. No containment between the two submodules is required. The statement includes the zero module and the case $P=M$.

## Sources

- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Submodule.map_mkQ_eq_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Basic.lean#L161-L163), with the [ambient ring and module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Basic.lean#L32-L37) and the [quotient projection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Defs.lean#L226-L232).
