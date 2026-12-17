# Almost every collection has a unique swaps preference

Let $X$ be a finite set, with observations $O$, the simplex $F$ of collections of observations and the swaps preferences as on the pages [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md) and [The swaps index recovers a monotone preference](swaps-index-recovers-monotone-preference.md). Let $H = \{f \in \mathbb R^O : \sum_{(A, a)} f(A, a) = 1\}$, the affine hyperplane containing $F$, with its $(|O| - 1)$-dimensional Lebesgue measure.

**Proposition.** The set of collections $f \in F$ with more than one swaps preference has Lebesgue measure zero in $H$.

## Depends on

- [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md)
- [The swaps index recovers a monotone preference](swaps-index-recovers-monotone-preference.md)

## Proof depends on

None beyond the statement prerequisites. For $P \in \mathcal P$ write $k_P(A, a) = |\{x \in A : x \mathrel P a\}|$, so the swaps preferences of $f$ are the minimizers of $P \mapsto \sum_{(A, a)} f(A, a)\, k_P(A, a)$.

1. If $f$ has two swaps preferences $P \ne P'$, then $\sum_{(A, a)} f(A, a)\, c(A, a) = 0$ with $c = k_P - k_{P'}$.
2. Since $P \ne P'$, some $x, y$ have $x \mathrel P y$ and $y \mathrel{P'} x$. Then $c(\{x, y\}, y) = 1$ and $c(\{x, y\}, x) = -1$, so $c$ is not a multiple of the all-ones vector.
3. Hence $\{f \in H : \sum c f = 0\}$ is an affine subspace of $H$ of dimension $|O| - 2$, a null set in $H$.
4. The set in the proposition lies in the union of these sets over the finitely many pairs $P \ne P'$, so it is null. (If $|X| = 1$ there is one preference and the set is empty.)

## Sources

- J. Apesteguia and M. A. Ballester, "A measure of rationality and welfare", *Journal of Political Economy* 123(6) (2015), 1278–1310, <https://doi.org/10.1086/683838>, Appendix B (Proposition 7 and its proof), p. 1306.
