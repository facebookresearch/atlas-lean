# Seven axioms characterize the Houtman–Maks index up to scale

Let $X$ be a finite set, with observations $O$, collections of observations $F$, preferences $\mathcal P$, $m(P, A)$, the set $R$, the perturbed collections and the axioms CONT, RAT, CONC, PWL and NEU as on the page [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md), and Varian's consistency (VC) as on the page [Five axioms characterize the Varian indices](varian-index-characterization.md). The *Houtman–Maks index* is

$$I_{HM}(f) = \min_{P \in \mathcal P} \sum_{(A, a) :\ a \ne m(P, A)} f(A, a).$$

The index $I$ satisfies *Houtman–Maks composition* (HMC) if for all $(A_1, a), (A_2, a) \in O$ with $A_1 \cap A_2 = \{a\}$ and every $r \in R$,

$$I(r^\varepsilon_{(A_1 \cup A_2, a)}) = \max\{I(r^\varepsilon_{(A_1, a)}),\ I(r^\varepsilon_{(A_2, a)})\}$$

for every sufficiently small $\varepsilon > 0$.

**Theorem.** An inconsistency index $I$ satisfies CONT, RAT, CONC, PWL, VC, HMC and NEU if and only if $I = K I_{HM}$ for some constant $K > 0$.

## Depends on

- [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md)
- [Five axioms characterize the Varian indices](varian-index-characterization.md)

## Sources

- J. Apesteguia and M. A. Ballester, "A measure of rationality and welfare", *Journal of Political Economy* 123(6) (2015), 1278–1310, <https://doi.org/10.1086/683838>, Section III.A (the Houtman–Maks index as the Varian index with unit weights), p. 1285, Section VI.C (Houtman–Maks composition and Proposition 6), p. 1301, and Appendix A.
