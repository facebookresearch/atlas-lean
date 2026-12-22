# An algebraic closure by polynomial relations

Let $k$ be a field. Let $T$ be an indeterminate. For each polynomial $f\in k[T]$ with leading coefficient $1$, take variables $X_{f,i}$ indexed by integers $0\leq i<\deg f$, and let $P$ be the polynomial ring over $k$ in all these variables. In $P$ take the ideal generated, for all such $f$, by the coefficients in $P$ of the polynomial $f(T)-\prod_{0\leq i<\deg f}(T-X_{f,i})\in P[T]$. Choose a maximal ideal $M$ containing this ideal. The construction defines $\overline{k}$ to be $P/M$, in the same Lean type universe as the carrier of $k$.

## Idea

For a monic quadratic, introduce two formal root names and impose its sum and product relations. The construction does this at once for every monic polynomial, then takes a field quotient.

## Statements

- [A chosen quotient imposing all monic factorizations](a-chosen-quotient-imposing-all-monic-factorizati.md) — `AlgebraicClosure`.
