# The path-component category of a topological category

For a category $\mathcal C$ enriched in $\mathsf{CG}_u$, its ordinary path-component category $\pi_0\mathcal C$ has the same objects and

$$
\operatorname{Hom}_{\pi_0\mathcal C}(x,y)=\pi_0^{\mathrm{path}}\mathcal C(x,y).
$$

The identity is $[1_x]$ and composition is $[g]\circ[f]=[g\circ f]$. A continuous enriched functor induces the functor on component categories with the same object map and the induced path-component maps on each morphism set.

## Proof sketch

The k-product path-component bijection and the induced map of the continuous composition map define the quotient composition. Coordinate paths and continuity show it is independent of representatives. Identity and associativity follow by quotient induction from the enriched identity and associativity laws. The same induction proves the functor laws.

## Depends on

- [Compactly generated enriched category](compactly-generated-enriched-category.md)
- [Path component quotient](../../../Topology/compactness/compactly-generated-spaces/path-component-quotient.md)

## Proof depends on

- [Path components functor](../../../Topology/compactness/compactly-generated-spaces/path-components-functor.md)
- [Path components k product](../../../Topology/compactness/compactly-generated-spaces/path-components-k-product.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [checked source](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Section 3.7, p. 336, definition of the path-component category.
