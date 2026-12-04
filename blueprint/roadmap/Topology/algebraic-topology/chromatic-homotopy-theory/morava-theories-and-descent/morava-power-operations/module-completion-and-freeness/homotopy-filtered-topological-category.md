# A homotopy-filtered category enriched in spaces

A category $\mathcal I$ enriched in spaces is filtered in Rezk's sense when every finite family of objects admits maps to a common target, including the empty family, and for every $r\ge0$, map $S^r\to\mathcal I(X,Y)$ admits a map $Y\to Z$ after which it extends to $D^{r+1}\to\mathcal I(X,Z)$. Its ordinary component category $\pi_0\mathcal I$ is filtered.

## Proof sketch

Nonemptiness and common targets give the first ordinary filtered axioms. Apply the $r=0$ extension property to a pair of parallel arrows; its connected extension makes their composites equal in the component category.

## Depends on

- [A category enriched in compactly generated spaces](../../../../../../CategoryTheory/enriched-categories/topological-categories/compactly-generated-enriched-category.md)
- [The path-component category of a topological category](../../../../../../CategoryTheory/enriched-categories/topological-categories/path-component-category.md)

## Expansion

The compactly generated enrichment and path-component category are the specified models. For applications to finite-free module presentations, retain the separate topological homotopy-colimit comparison and stable homotopy-group calculation: the bar construction and filteredness of the component category alone do not prove that calculation.

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), §3.7, p. 336 (arXiv v2 §3.13); actual publisher image verifies r≥0.
