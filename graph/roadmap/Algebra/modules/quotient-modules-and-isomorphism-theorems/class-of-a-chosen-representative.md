# Class of a chosen representative in a quotient module

Let $R$ be a ring with identity, not necessarily commutative, let $M$ be a left $R$-module and let $N$ be a submodule of $M$. Write $q\colon M\to M/N$ for the map $x\mapsto x+N$ and $\operatorname{out}(y)\in M$ for the representative selected by the quotient's choice function for a class $y\in M/N$.

For every $y\in M/N$,

$$
q(\operatorname{out}(y))=y.
$$

This includes $N=0$ and $N=M$. The choice function is a map of sets, with no linearity assumption.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Submodule.Quotient.mk_out`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Defs.lean#L153-L154 "Submodule.Quotient.mk_out").
