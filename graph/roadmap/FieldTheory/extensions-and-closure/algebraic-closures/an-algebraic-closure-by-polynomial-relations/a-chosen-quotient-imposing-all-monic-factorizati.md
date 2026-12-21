# A chosen quotient imposing all monic factorizations

Let $k$ be a field. Let $T$ be an indeterminate. For each polynomial $f\in k[T]$ with leading coefficient $1$, take variables $X_{f,i}$ indexed by integers $0\leq i<\deg f$, and let $P$ be the polynomial ring over $k$ in all these variables. In $P$ take the ideal generated, for all such $f$, by the coefficients in $P$ of the polynomial $f(T)-\prod_{0\leq i<\deg f}(T-X_{f,i})\in P[T]$. Choose a maximal ideal $M$ containing this ideal. The construction defines $\overline{k}$ to be $P/M$, in the same Lean type universe as the carrier of $k$.

Source: Mathlib, [AlgebraicClosure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsAlgClosed/AlgebraicClosure.lean#L127 "AlgebraicClosure").
