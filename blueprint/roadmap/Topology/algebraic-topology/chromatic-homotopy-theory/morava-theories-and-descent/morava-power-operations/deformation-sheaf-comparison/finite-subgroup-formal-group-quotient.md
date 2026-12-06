# Quotient of a formal group by a finite subgroup

Let $R$ be a complete local ring of residue characteristic $p$, let $G$ be a one-dimensional commutative formal group over $R$, and let $K\subset G$ be a finite locally free closed subgroup scheme of rank $p^r$. There is a quotient formal group $G/K$ with quotient homomorphism $q:G\to G/K$, finite locally free of rank $p^r$ and with scheme-theoretic kernel $K$. This quotient commutes with continuous local base change. Over the residue field the quotient identifies canonically with the Frobenius twist $G_{\kappa_R}^{(p^r)}$, with $q$ reducing to the $r$th relative Frobenius under this identification.

## Proof sketch

Choose a coordinate $x$ on $G$. If $\mu:G\times K\to G$ is addition and $\pi:G\times K\to G$ is the projection, then $y=N_\pi(\mu^*x)$ is invariant under translation by $K$. Over the residue field $K$ has coordinate algebra $\kappa_R[x]/(x^{p^r})$, so multiplication by $\mu^*x$ is triangular with diagonal $x$, and $y$ reduces to $x^{p^r}$. Adic division makes $R[[x]]$ finite free over $R[[y]]$ with basis $1,x,\ldots,x^{p^r-1}$. Its fibre over $y=0$ is $K$: the norm vanishes on $K$, and the induced surjection between two finite free rank-$p^r$ algebras is an isomorphism. The equalizer for translation identifies the quotient algebra with $R[[y]]$; the group law descends by faithful flatness. The norm and the construction by adic division commute with base change, giving the stated residue identification.

## Depends on

- [Commutativity of a formal group law](../../../../../../RingTheory/formal-power-series/commutative-formal-group-law.md)

## Sources

- N. P. Strickland, [*Finite subgroups of formal groups*](https://doi.org/10.1016/S0022-4049(96)00113-2), Journal of Pure and Applied Algebra 121(2) (1997), 161–208, the quotient formal group construction; [author's expanded edition](https://strickland1.org/research/subgp.pdf), §5, Theorem 5.3 and its proof.
- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, §11.2 and Proposition 11.4 (pp. 369, 371); arXiv:0902.2499v2, §11.2 and Proposition 11.9.
