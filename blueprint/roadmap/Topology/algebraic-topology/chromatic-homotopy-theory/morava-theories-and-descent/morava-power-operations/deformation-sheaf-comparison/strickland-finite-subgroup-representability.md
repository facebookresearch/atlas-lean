# Finite subgroups of the universal formal group

Fix a prime $p$, a perfect field $k$ of characteristic $p$, and a height-$n$ one-dimensional commutative formal group $G_0/k$, with $n\ge 1$. Write $L$ for the Lubin–Tate ring and $G_{\mathrm{univ}}$ for the universal deformation. For each $r\ge 0$, the functor on complete local $L$-algebras with continuous local structure map that sends $h:L\to R$ to the finite locally free closed subgroup schemes of $h^*G_{\mathrm{univ}}$ of rank $p^r$ is represented over $L$ by $\operatorname{Spf} L[r]$. The ring $L[r]$ is complete local with residue field $k$, and is free as an $L$-module of rank the number of subgroups of order $p^r$ in $(\mathbb Q_p/\mathbb Z_p)^n$. For $r=0$ the source map identifies $L[0]$ with $L$.

## Proof sketch

In a coordinate, the scheme of degree-$p^r$ divisors of the universal group represents the coefficients of a monic distinguished polynomial $f(X)$ of degree $p^r$. For a subgroup, impose the identity and inverse conditions and the vanishing of the coefficients of $f(F(X,Y))$ in the finite free quotient by $(f(X),f(Y))$, where $F$ is the formal group law. These equations define a closed formal subscheme and commute with pullback. Over a residue field the only degree-$p^r$ divisor is defined by $X^{p^r}$, which is the Frobenius kernel. For complete local test rings the distinguished-polynomial presentation is interpreted by adic division: reduce modulo each power of the maximal ideal and take the compatible remainders. This gives the same closed condition without a Noetherian hypothesis on the test ring. Strickland bounds the number of generators, computes the generic rank by inverting $p$ over a level-structure cover, and descends finite flatness along the faithfully flat cover. A finite flat module over the local coefficient ring $L$ is free.

## Depends on

- [Lubin–Tate representability](../../../../../../RingTheory/formal-power-series/lubin-tate-deformation-representability.md)
- [Change of base for marked formal group deformations](marked-formal-group-deformation.md)

## Sources

- N. P. Strickland, [*Finite subgroups of formal groups*](https://doi.org/10.1016/S0022-4049(96)00113-2), Journal of Pure and Applied Algebra 121(2) (1997), 161–208, classification of subgroups (Theorem 42 as cited in *Morava E-theory of symmetric groups*, §9); [author's expanded edition](https://strickland1.org/research/subgp.pdf), §10, Theorem 10.1, particularly §§10.1 and 10.3–10.5.
- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, §§11.1 and 11.4, Proposition 11.5 and §11.6 (pp. 369–371); arXiv:0902.2499v2, §§11.1 and 11.6, Proposition 11.10 and §11.12.
