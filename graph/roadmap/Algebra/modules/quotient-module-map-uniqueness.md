# Universal property of the quotient module: uniqueness

Let $R$ be a ring with identity, $M$ and $P$ left $R$-modules, and $N$ a submodule of $M$. If two $R$-linear maps $g,h\colon M/N\to P$ satisfy

$$
g(x+N)=h(x+N)\qquad\text{for every }x\in M,
$$

then $g=h$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Submodule.quot_hom_ext](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Defs.lean#L217-L223) with [the source module and submodule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Defs.lean#L34-L35).
