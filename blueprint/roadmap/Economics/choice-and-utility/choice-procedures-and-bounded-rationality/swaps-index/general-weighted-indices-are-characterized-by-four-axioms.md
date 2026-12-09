# Four axioms characterize the general weighted indices

Let $X$ be a finite set, with collections of observations $F$, preferences $\mathcal P$, $m(P, A)$ and the axioms CONT, RAT, CONC and PWL as on the page [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md). A *weight function* assigns to each $P \in \mathcal P$ and each observation $(A, a)$ a number $w(P, A, a) \ge 0$ with $w(P, A, a) = 0$ if and only if $a = m(P, A)$. Its *general weighted index* is

$$I_G(f) = \min_{P \in \mathcal P} \sum_{(A, a)} f(A, a)\, w(P, A, a).$$

**Theorem.** An inconsistency index satisfies CONT, RAT, CONC and PWL if and only if it is the general weighted index of some weight function.

## Depends on

- [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md)

## Proof depends on

None beyond the statement prerequisites for the "if" direction.

The source proves the "only if" direction in steps 1–3 of its proof of Theorem 2, setting

$$w(P_r, A, a) = I(\alpha_r \mathbf 1_{(A, a)} + (1 - \alpha_r) r) / \alpha_r$$

for each $r$ in the set $R$ and a small $\alpha_r > 0$.

## Sources

- J. Apesteguia and M. A. Ballester, "A measure of rationality and welfare", *Journal of Political Economy* 123(6) (2015), 1278–1310, <https://doi.org/10.1086/683838>, Section VI.A (the general weighted index and Proposition 2) and Appendix A (proof of Theorem 2, steps 1–3), pp. 1298–1299 and 1296–1297.
