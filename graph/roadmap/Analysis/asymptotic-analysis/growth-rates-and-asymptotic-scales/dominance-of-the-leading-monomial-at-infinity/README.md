# Dominance of the leading monomial at infinity

For a polynomial $P$ over a linearly and strictly ordered normed field with its order topology, $P(x)$ is asymptotically equivalent as $x→+∞$ to its leading coefficient times $x^{\deg_{ℕ}P}$, with natural degree zero for the zero polynomial. Writing $m(x)$ for this leading monomial, equivalence means $P(x)-m(x)=o(m(x))$: for every real $ε>0$, eventually $‖P(x)-m(x)‖≤ε‖m(x)‖$. This formulation also covers $P=0$ without division.

## Idea

Lower powers are negligible compared with the leading power. For the zero polynomial both sides vanish identically.

## Statements

- [A polynomial is equivalent to its leading monomial](a-polynomial-is-equivalent-to-its-leading-monomi.md) (`Polynomial.isEquivalent_atTop_lead`)

## In Mathlib

- [`Polynomial.zero_le_eval_of_roots_le_of_leadingCoeff_nonneg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/Order.lean#L64 "Polynomial.zero_le_eval_of_roots_le_of_leadingCoeff_nonneg") — controlling the sign of an evaluation beyond the roots (`Analysis/Polynomial/Order`).
