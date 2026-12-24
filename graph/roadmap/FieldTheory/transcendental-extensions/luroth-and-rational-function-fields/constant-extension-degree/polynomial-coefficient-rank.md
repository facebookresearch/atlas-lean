# Module rank after adjoining a polynomial indeterminate

Let $R$ and $S$ be commutative rings with identity and fix an $R$-algebra structure on $S$. Assume $R$ has no zero divisors: if $ab=0$ in $R$, then $a=0$ or $b=0$. Use the same indeterminate $X$ in both polynomial rings. The map $R[X]\to S[X]$ applies the structure map to the coefficients and sends $X$ to $X$. For this scalar action,

$$\operatorname{rank}_{R[X]} S[X]=\operatorname{rank}_R S.$$

Both ranks are cardinals: the rank of a module is the supremum of the cardinalities of its linearly independent subsets. There is no assumption that $S$ has no zero divisors, or that $S$ is free or finitely generated as an $R$-module.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [rank_polynomial_polynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Integral.lean#L610 "rank_polynomial_polynomial").
