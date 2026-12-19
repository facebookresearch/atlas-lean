# Divisibility of the number of common polynomial zeros

Let $K$ be a finite field of characteristic $p$ and $I$ a finite variable set, both with decidable equality. Let $(f_j)_{j\in J}$ be polynomials in $K[X_i\mid i\in I]$ and let $S\subseteq J$ be finite. If $\sum_{j\in S}\deg_{\mathrm{tot}} f_j<|I|$, then $p$ divides the number of assignments $x:I\to K$ for which $f_j(x)=0$ for every $j\in S$. Total degree is taken to be zero for the zero polynomial; $S$ need not be nonempty.

## Idea

The common-zero count sums over a finite grid. The degree bound is imposed on the family as a whole, not independently on each equation.

## Statements

- [A degree-sum bound makes the zero count divisible by the characteristic](a-degree-sum-bound-makes-the-zero-count-divisibl.md) — `char_dvd_card_solutions_of_sum_lt`.
