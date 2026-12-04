# A Sullivan quasi-isomorphism has a homotopy inverse

A quasi-isomorphism $f:M\to N$ between positive absolute ordered free Sullivan cochain algebras has a cochain-algebra map $g:N\to M$ with $fg\simeq\mathrm{id}_N$ and $gf\simeq\mathrm{id}_M$ in Sullivan homotopy. Minimality is not required for this assertion.

## Proof sketch

Class transport for the source $N$ gives $g$ with $fg$ homotopic to its identity. Precompose that homotopy with $f$, yielding $fgf\simeq f$. Class transport for the source $M$ is injective after postcomposition with $f$, so it implies $gf\simeq\mathrm{id}_M$. Both homotopies use the source cylinder and preserve the rational base.

## Depends on

- [Quasi-isomorphisms of homological complexes](../../../../../../CategoryTheory/homological-algebra/unbounded-injective-complexes/quasi-isomorphism-of-complexes.md)
- [Ordered free extensions over a cochain algebra](../cylinders-and-contractible-pairs/relative-ordered-free-extension.md)
- [Sullivan homotopy relative to the base](source-cochain-algebra-homotopy.md)

## Proof depends on

- [Sullivan homotopy classes are invariant under quasi-isomorphism](quasi-isomorphism-sullivan-homotopy-class-transport.md)
- [Composition respects Sullivan homotopy](sullivan-homotopy-composition.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Corollary 3.6 p285, applied to the identity class and then injectivity.
