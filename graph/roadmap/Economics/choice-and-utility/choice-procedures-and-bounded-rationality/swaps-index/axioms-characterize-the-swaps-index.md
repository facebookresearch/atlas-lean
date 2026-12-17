# Seven axioms characterize the swaps index

Let $I$ be an inconsistency index on the collections of observations over a finite set $X$, with the axioms and the swaps index $I_S$ as on the page [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md).

**Theorem.** $I$ satisfies CONT, RAT, CONC, PWL, OC, DC and NEU if and only if $I = K I_S$ for some constant $K > 0$.

## Depends on

- [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md)

## Proof depends on

The source's "only if" direction has seven steps. Steps 1–3 use CONT, RAT, CONC and PWL, through the construction in the proof of its Lemma 1, to write $I(f) = \min_{P} \sum_{(A, a)} f(A, a)\, w(P, A, a)$ with weights $w(P, A, a) \ge 0$ that vanish exactly when $a = m(P, A)$. The later steps use OC, DC and NEU to show that $w(P, A, a) = K\,|\{x \in A : x \mathrel{P} a\}|$.

## Sources

- J. Apesteguia and M. A. Ballester, "A measure of rationality and welfare", *Journal of Political Economy* 123(6) (2015), 1278–1310, <https://doi.org/10.1086/683838>, Section V, Theorem 2 and its proof, pp. 1295–1298.
