# Induced map between quotient modules

Let $R$ and $S$ be rings with identity and $\sigma\colon R\to S$ a unital ring homomorphism. Let $N$ be a submodule of a left $R$-module $M$ and $Q$ a submodule of a left $S$-module $P$. Suppose $f\colon M\to P$ is additive, satisfies $f(rx)=\sigma(r)f(x)$ for every $r\in R$ and $x\in M$, and sends $N$ into $Q$.

The *induced map* is the $\sigma$-semilinear map

$$
\bar f\colon M/N\longrightarrow P/Q,\qquad x+N\longmapsto f(x)+Q.
$$

It is the [factorization through $M/N$](quotient-module-lift.md) of the composite of $f$ with the projection $P\to P/Q$. For $S=R$ and $\sigma$ the identity, $\bar f$ is $R$-linear.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Submodule.mapQ, Submodule.mapQ_apply and Submodule.mapQ_mkQ](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Basic.lean#L165-L178) with [the source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Basic.lean#L34-L37) and [target](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Basic.lean#L111) modules.
