# Bias toward concentrated advantages

Let $C$, $U$, $\Delta_k$, $g$ and $\tilde U$ be as in [focus-weighted utility](focus-weighted-utility.md), and assume $g > 0$. Fix $F > f > 0$ and $c \in C$. For $c' \in C \setminus \{c\}$ let $A(c') = \{k : u_k(c_k) > u_k(c'_k)\}$ be the attributes in which $c$ is better than $c'$. Suppose that for every $c' \in C \setminus \{c\}$:
1. $A(c')$ is nonempty and $u_k(c_k) - u_k(c'_k) > F$ for every $k \in A(c')$; and
2. $\Delta_l(C) < f$ for every attribute $l \notin A(c')$.

Then $\tilde U(c, C) > \tilde U(c', C)$ for every $c' \in C \setminus \{c\}$ with

$$U(c') - U(c) < F\Big[\frac{g(F)}{g(f)} - 1\Big].$$

In particular the decision maker chooses no such $c'$.

## Depends on

- [Focus-weighted utility](focus-weighted-utility.md)

## Proof depends on

None beyond the statement prerequisites: the source proof (Appendix D) uses only the definition of focus-weighted utility, that $g$ is strictly increasing with $g(f) > 0$, and elementary inequalities.

## Sources

- B. Kőszegi and A. Szeidl, "A model of focusing in economic choice", *Quarterly Journal of Economics* 128(1) (2013), 53–104, <https://doi.org/10.1093/qje/qjs049>, Proposition 1 (bias toward concentration) and its proof in Appendix D (compared against the page images of p. 64 and the proof). The source states the hypotheses in words: (i) "the advantages of $c$ relative to any alternative in $C$ are all greater than $F$" and (ii) "any disadvantage any option in $C$ has in the other attributes is lower than $f$". The page writes them in the form the proof uses (the advantage set is nonempty, each advantage exceeds $F$, and the utility range of every attribute outside the advantage set is below $f$). The page adds the assumption $g > 0$, which the source does not state; with it the bound $F[g(F)/g(f) - 1]$ is positive and the final inequality of the proof goes through.
