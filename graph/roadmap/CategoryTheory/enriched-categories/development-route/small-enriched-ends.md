# Small enriched ends as equalizers

Let $V$ be symmetric monoidal closed. Assume its underlying category $V_0$ is
locally small and has all small limits. Let $A$ be a $V$-category whose objects form
a small set, and let $T:A^{\mathrm{op}}\otimes A\to V$ be a $V$-functor. Write $[U,W]$
for the internal hom.

The end of $T$ exists. In $V_0$ it is the equalizer

$$
\int_{x\in A} T(x,x)\xrightarrow{\lambda}
\prod_{x\in A}T(x,x)
\rightrightarrows
\prod_{x,y\in A}[A(x,y),T(x,y)].
$$

Specifically, write $p_x$ for the first product's projection and $q_{xy}$ for the
second product's projection. With $\rho_{xy},\sigma_{xy}$ the transposes of the two
partial functor maps in the [definition of the end](enriched-end.md), the parallel
arrows and end projections are given by

$$
q_{xy}\circ\rho=\rho_{xy}\circ p_x,\qquad
q_{xy}\circ\sigma=\sigma_{xy}\circ p_y,\qquad
\lambda_x=p_x\circ\lambda.
$$

No nonemptiness assumption is made on the indexing set.

## Depends on

- [End of an enriched functor into the base](enriched-end.md)
- [Monoidal closed category](../../monoidal-categories/closed-monoidal-categories/monoidal-closed-category.md)
- [Limit of a diagram](../../limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)

## Proof depends on

- [Equalizer of the two product relation maps](../../limits-and-colimits/shapes-of-limits/products-coproducts-and-cofans/product-relation-mapping/hom.md)
- [Relations on its projections](../../limits-and-colimits/shapes-of-limits/products-coproducts-and-cofans/product-relation-mapping/condition.md)
- [Maps into the equalizer and compatible families](../../limits-and-colimits/shapes-of-limits/products-coproducts-and-cofans/product-relation-mapping/representation-equiv.md)

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §1.2, p. 9, for smallness;
  §2.1, p. 27, (2.1)–(2.2), before the extension of the term “small”.
