# A degree-sum bound makes the zero count divisible by the characteristic

Let $K$ be a finite field of characteristic $p$ and $I$ a finite variable set, both with decidable equality. Let $J$ be an index set, let $X_i$ be an indeterminate for each $i\in I$, and let $(f_j)_{j\in J}$ be a family of polynomials over $K$ in these indeterminates. Choose a finite subset $S\subseteq J$. If $\sum_{j\in S}\deg_{\mathrm{tot}} f_j<|I|$, then $p$ divides the number of assignments $x:I\to K$ for which $f_j(x)=0$ for every $j\in S$. Total degree is taken to be zero for the zero polynomial; $S$ need not be nonempty.

Source: Mathlib, [char_dvd_card_solutions_of_sum_lt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/ChevalleyWarning.lean#L109 "char_dvd_card_solutions_of_sum_lt").
