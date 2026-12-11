# Reflection after evaluation in a unital ring

Let $R$ be a ring with identity, not assumed commutative or nontrivial, and let $x\in R$. For $n\ge0$, evaluate the integer polynomial $L_n$ of the [Shifted Legendre polynomials](../../../NumberTheory/diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/shifted-legendre-polynomials.md) definition using the canonical map $\mathbb Z\to R$ on coefficients. Then

$$L_n(x)=(-1_R)^n L_n(1_R-x).$$

This is an equality in $R$ at each individual $x$. The integer coefficients act by central elements of $R$; no centrality assumption on $x$ is required.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.shiftedLegendre_eval_symm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ShiftedLegendre.lean#L110 "Polynomial.shiftedLegendre_eval_symm").
