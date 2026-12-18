# Connected groupoids are equivalent to their automorphism groups

Let $\mathsf{G}$ be a groupoid that is connected: it has at least one object, and any two objects are joined by a finite zigzag of morphisms. Let $g$ be an object of $\mathsf{G}$, and let $\operatorname{End}(g)$ be the monoid of endomorphisms of $g$ with product $f \cdot h = f \circ h$ and unit $1_g$; every element is invertible, so it is the automorphism group of $g$. Let $\mathrm{B}\operatorname{End}(g)$ be its one-object category, in which the composite of $x$ followed by $y$ is $y \cdot x$. The functor $\mathrm{B}\operatorname{End}(g) \to \mathsf{G}$ that sends the unique object to $g$ and each endomorphism to itself is an equivalence of categories.

The functor is the one that a monoid homomorphism into $\operatorname{End}(g)$ induces, here the identity homomorphism. It is full and faithful by construction, and essentially surjective because any two objects of a connected groupoid are joined by a morphism.

## Expansion

Statement prerequisites:

- [Groupoid](groupoids-and-their-vertex-groups/groupoid.md)
- [Connected category](connected-category.md)
- [Endomorphism monoid of an object](../categories-and-functors/isomorphisms-and-retracts/endomorphism-monoid.md)
- [One-object category of a monoid](one-object-categories-and-monoids/single-object-category.md)
- [Functor from a one-object category given by endomorphisms](one-object-categories-and-monoids/single-object-functor.md)
- [Equivalence of categories](../categories-and-functors/equivalences-of-categories/equivalence-of-categories.md)

Proof prerequisites:

- [In a preconnected groupoid any two objects are joined by a morphism](preconnected-groupoid-hom-nonempty.md)
- [A full, faithful and essentially surjective functor is an equivalence](../categories-and-functors/equivalences-of-categories/functor-as-equivalence.md)

## Sources

- Emily Riehl, [*Category Theory in Context*](https://github.com/emilyriehl/emilyriehl.github.io/blob/accf376e84029fa27086a56b12da7b31642d3ff3/files/context.pdf), second-edition author manuscript, November 19, 2026 snapshot, Proposition 1.5.13 and its proof (the inclusion $\mathrm{B}G \hookrightarrow \mathsf{G}$ of the automorphism group $G = \mathsf{G}(g,g)$ is full and faithful by definition and essentially surjective by connectedness; Theorem 1.5.9 then applies), with $\mathrm{B}G$ as in Example 1.1.4(ii).
