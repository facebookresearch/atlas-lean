# Six axioms characterize the positional swaps indices

Let $X$ be a finite set with $k$ elements, with collections of observations $F$, preferences $\mathcal P$ and the axioms CONT, RAT, CONC, PWL, DC and NEU as on the page [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md). For $P \in \mathcal P$ and $x \in X$ let $\hat x(P) = 1 + |\{y \in X : y \mathrel P x\}|$ be the position of $x$ in $P$. For numbers $w_{i, j} > 0$, $1 \le i < j \le k$, the *positional swaps index* is

$$I_{PS}(f) = \min_{P \in \mathcal P} \sum_{(A, a)} f(A, a) \sum_{x \in A :\ x \mathrel P a} w_{\hat x(P), \hat a(P)}.$$

**Theorem.** An inconsistency index satisfies CONT, RAT, CONC, PWL, DC and NEU if and only if it is a positional swaps index.

## Depends on

- [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md)

## Sources

- J. Apesteguia and M. A. Ballester, "A measure of rationality and welfare", *Journal of Political Economy* 123(6) (2015), 1278–1310, <https://doi.org/10.1086/683838>, Section VI.B (the positional swaps index and Proposition 4), p. 1300, and Appendix A.
