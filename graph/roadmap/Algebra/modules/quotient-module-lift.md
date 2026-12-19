# Universal property of the quotient module: factorization

Let $R$ and $S$ be rings with identity, $\sigma\colon R\to S$ a unital ring homomorphism, $M$ a left $R$-module and $P$ a left $S$-module. Suppose $f\colon M\to P$ is additive and $f(rx)=\sigma(r)f(x)$ for all $r\in R$ and $x\in M$.

For a submodule $N\subseteq M$ with $N\subseteq\ker f$, the map induced by $f$ on the quotient is the $\sigma$-semilinear map

$$
\widetilde f\colon M/N\longrightarrow P,\qquad x+N\longmapsto f(x).
$$

For $S=R$ and $\sigma$ the identity, this gives the linear factorization of $f$ through $M/N$. See also [uniqueness of the factorization](quotient-module-map-uniqueness.md).

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Submodule.liftQ, Submodule.liftQ_apply and Submodule.liftQ_mkQ](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Basic.lean#L111-L124) with [the source module and submodule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Basic.lean#L34-L37).
