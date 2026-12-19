# The enriched hom bifunctor

Let $V$ be symmetric monoidal closed with locally small underlying category $V_0$.
Write $[X,Y]$ for the internal hom, the hom-object from $X$ to $Y$ in the
self-enrichment of $V$. Let $A$ be a $V$-category and let $A^{\mathrm{op}}$ be its
opposite, with hom-objects reversed and composition using the symmetry.

The covariant and contravariant representables are the partial functors of a
$V$-functor

$$
\operatorname{Hom}_A:A^{\mathrm{op}}\otimes A\longrightarrow V,
\qquad (x,y)\longmapsto A(x,y).
$$

For fixed $x$, the functor $A(x,-)$ acts on hom-objects by the map

$$
A(y,z)\to [A(x,y),A(x,z)]
$$

adjoint to composition $A(x,y)\otimes A(y,z)\to A(x,z)$, with tensor factors in
order of application. For fixed $y$, the functor $A(-,y)$ is the corresponding
representable of $A^{\mathrm{op}}$ at $y$.

## Depends on

- [Enriched category](../categories-enriched-in-a-monoidal-category/statement.md)
- [Enriched functor](enriched-functor.md)
- [Monoidal closed category](../../monoidal-categories/closed-monoidal-categories/monoidal-closed-category.md)
- [Tensor product hom-objects](../enriched-tensor-product/e-hom-tensor-eq.md)
- [Covariant enriched representable](../enriched-natural-transformations-and-yoneda/representable/covariant-representable.md)
- [Contravariant enriched representable](../enriched-natural-transformations-and-yoneda/representable/contravariant-representable.md)

## Proof depends on

- [Compatibility of partial enriched functors](partial-functors.md)

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §1.4, (1.19)–(1.21);
  §1.5, (1.23) and p. 14 on symmetry; §1.6, p. 15, (1.28)–(1.29) and the paragraph
  following (1.29).
