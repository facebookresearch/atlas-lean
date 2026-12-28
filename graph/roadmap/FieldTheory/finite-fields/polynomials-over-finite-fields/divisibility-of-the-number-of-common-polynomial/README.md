# Divisibility of the number of common polynomial zeros

Let $K$ be a finite field of characteristic $p$ and $I$ a finite variable set, both with decidable equality. Let $J$ be an index set, let $X_i$ be an indeterminate for each $i\in I$, and let $(f_j)_{j\in J}$ be a family of polynomials over $K$ in these indeterminates. Choose a finite subset $S\subseteq J$. If $\sum_{j\in S}\deg_{\mathrm{tot}} f_j<|I|$, then $p$ divides the number of assignments $x:I\to K$ for which $f_j(x)=0$ for every $j\in S$. Total degree is taken to be zero for the zero polynomial; $S$ need not be nonempty. This is the Chevalley–Warning theorem.

## Idea

Write $q=|K|$. At a common zero, every factor of $\prod_{j\in S}(1-f_j(x)^{q-1})$ is one. At any other point, some $f_j(x)$ is nonzero, so its $(q-1)$st power is one and that factor vanishes. Summing the product over $K^I$ therefore counts the common zeros in $K$. The [degree estimate in the proof](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/ChevalleyWarning.lean#L109 "char_dvd_card_solutions_of_sum_lt") makes this sum zero in $K$, so the integer count is divisible by $p$.

## Statements

- [A degree-sum bound makes the zero count divisible by the characteristic](a-degree-sum-bound-makes-the-zero-count-divisibl.md) — `char_dvd_card_solutions_of_sum_lt`.
