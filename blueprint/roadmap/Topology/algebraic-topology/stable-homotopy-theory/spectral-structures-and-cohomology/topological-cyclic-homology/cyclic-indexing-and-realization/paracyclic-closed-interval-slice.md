# Closed intervals give terminal paracyclic slices

Fix $T=\frac1n\mathbb Z$, $n\ge1$, and let $\mathcal C_T=\Delta\times_{\Lambda_\infty}(\Lambda_\infty)_{/T}$. An object is $(S,\phi)$ with $\phi:j_\infty S\to T$. For $a,b\in T$ with $0\le b-a\le1$, let $\mathcal C_T[a,b]$ be the full subcategory satisfying $\phi(\{0\}\times S)\subseteq[a,b]$.

There is an equivalence $\mathcal C_T[a,b]\simeq\Delta_{/Q}$, where $Q=T\cap[a,b]$ is the finite nonempty ordered set. Consequently this subcategory has a terminal object and a contractible nerve.

## Proof sketch

Restrict $\phi$ to its fundamental region. Its values form a nondecreasing map $S\to Q$. Conversely extend any such map by integer translations; the bound $b-a\le1$ guarantees monotonicity across successive periods, including equality at an endpoint. These constructions are inverse on objects and morphisms. The identity $Q\to Q$ is terminal in $\Delta_{/Q}$; its terminal contraction contracts the nerve.

## Depends on

- [The simplex embedding into paracyclic indexing](simplex-to-paracyclic-functor.md)
- [Nerve of a category](../../../../../simplicial-homotopy-theory/nerve-of-category.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), TheoremB.3 proof, pp382–383, closed-interval variant of the finite interval slice calculation. The explicit endpoint argument repairs the printed half-open cover.
