# Five axioms characterize the Varian indices

Let $X$ be a finite set, with observations $O$, collections of observations $F$, preferences $\mathcal P$, the set $R$, $P_r$, the perturbed collections and the axioms CONT, RAT, CONC and PWL as on the page [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md). For numbers $w^A_x > 0$, one for each nonempty $A \subseteq X$ and $x \in A$, the *Varian index* is

$$I_V(f) = \min_{P \in \mathcal P} \sum_{(A, a)} f(A, a) \max_{x \in A :\ x \mathrel P a} w^A_x,$$

with the maximum over the empty set read as $0$. For $r \in R$ and $(A, a) \in O$ let $R^r_{(A, a)}$ be the set of $\tilde r \in R$ whose two $P_{\tilde r}$-greatest elements of $X$ both lie in $A$ and whose $P_{\tilde r}$-greatest element $x$ satisfies $x \mathrel{P_r} a$; for such $\tilde r$ let $z_{\tilde r}$ be its second $P_{\tilde r}$-greatest element. The index $I$ satisfies *Varian's consistency* (VC) if for every $(A, a) \in O$ and every $r \in R$,

$$I(r^\varepsilon_{(A, a)}) = \max_{\tilde r \in R^r_{(A, a)}} I(\tilde r^{\,\varepsilon}_{(A, z_{\tilde r})})$$

for every sufficiently small $\varepsilon > 0$, with the maximum over the empty set read as $0$.

**Theorem.** An inconsistency index satisfies CONT, RAT, CONC, PWL and VC if and only if it is a Varian index.

## Depends on

- [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md)

## Sources

- J. Apesteguia and M. A. Ballester, "A measure of rationality and welfare", *Journal of Political Economy* 123(6) (2015), 1278–1310, <https://doi.org/10.1086/683838>, Section III.A (Varian's index, footnote 9), pp. 1284–1285, and Section VI.C (Varian's consistency, footnote 21, Proposition 5), pp. 1300–1301, and Appendix A.
    - The source introduces the weights as proportions of income, "$w^A_x \in (0, 1]$" (Section III.A, p. 1284). Its proof of Proposition 5 (Appendix A, p. 1305) takes $w^A_x$ to be the weight $w(P_r, A, y)$ of a general weighted index, where "$w(P, A, a) \in \mathbb R_{++}$" whenever $a \ne m(P, A)$ (Section VI.A, p. 1299), and concludes "This proves that the index is Varian's index." The page takes the weights as that proof does.
