# A homotopy-filtered category enriched in spaces

A category $\mathcal I$ enriched in spaces is filtered in Rezk's sense when every finite family of objects admits maps to a common target, including the empty family, and for every $r\ge0$, every map $S^r\to\mathcal I(X,Y)$ admits a map $Y\to Z$ after which it extends to $D^{r+1}\to\mathcal I(X,Z)$. Its ordinary component category $\pi_0\mathcal I$ is filtered.

## Proof sketch

The empty family supplies a nonempty category. The common-target condition
survives passage to path components. Apply the extension property for $r=0$
to two parallel arrows: the extension to $D^1$ is a path between their
postcomposites, so they become equal in the component category.

## Depends on

- [Category enriched over a monoidal category](../../../../../../CategoryTheory/enriched-categories/enriched-category.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, §3.7, p. 336 (arXiv v2 §3.13); the $r=0$ case is included.
