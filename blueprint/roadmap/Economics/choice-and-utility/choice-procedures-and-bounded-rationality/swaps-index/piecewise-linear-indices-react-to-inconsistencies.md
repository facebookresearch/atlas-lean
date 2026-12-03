# Piecewise linear indices react to the mass of an inconsistency

Let $I$ be an inconsistency index, with $F$, $R$, $P_r$ and the perturbed collections as on the page [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md). Let $r \in R$, and let $(A, a)$ be an observation with $a \ne m(P_r, A)$.

**Proposition.** If $I$ satisfies CONT, RAT and PWL, there are $\bar\varepsilon > 0$ and $c > 0$ with $I(r^{\varepsilon}_{(A, a)}) = c\,\varepsilon$ for $0 \le \varepsilon \le \bar\varepsilon$; in particular $I(r^{\varepsilon_1}_{(A, a)}) > I(r^{\varepsilon_2}_{(A, a)})$ whenever $\bar\varepsilon \ge \varepsilon_1 > \varepsilon_2 \ge 0$.

## Depends on

- [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md)

## Proof depends on

None beyond the statement prerequisites. Write $\varepsilon_0 = 1/(2(2^k - 1))$, $d_A = \mathbf 1_{(A, a)} - \mathbf 1_{(A, m(P_r, A))}$, so $r^{\varepsilon}_{(A, a)} = r + \varepsilon d_A$.

For $0 < \varepsilon \le \varepsilon_0$ the collection $r + \varepsilon d_A$ gives positive mass to $(A, a)$ and to $(A, m(P_r, A))$ with $a \ne m(P_r, A)$, so it is not rationalizable and RAT gives $I(r + \varepsilon d_A) > 0$; $r$ is rationalizable, so $I(r) = 0$. PWL covers $F$ by finitely many subsets, so one of them contains $r + t_n d_A$ for a sequence $\varepsilon_0 \ge t_1 > t_2 > \dots$ with $t_n \to 0$. By PWL, $t \mapsto I(r + t d_A)$ is affine on each $[t_n, t_1]$, hence affine on $(0, t_1]$, and by CONT affine on $[0, t_1]$ with value $0$ at $0$. So $I(r + \varepsilon d_A) = c\,\varepsilon$ on $[0, t_1]$, and $c > 0$ because $I(r + t_1 d_A) > 0$. Take $\bar\varepsilon = t_1$.

## Sources

- J. Apesteguia and M. A. Ballester, "A measure of rationality and welfare", *Journal of Political Economy* 123(6) (2015), 1278–1310, <https://doi.org/10.1086/683838>, Section V, Lemma 1, part 1 (reactivity to the mass of an inconsistency), p. 1295.
    - The proof is the page's own.
