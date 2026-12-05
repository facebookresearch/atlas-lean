# Cartesian equivalences form a perfect class

For U-small S, the Cartesian equivalences in marked simplicial sets over S form a perfect morphism class.

## Proof sketch

Choose the filtered-colimit-preserving replacement $T$ by naturally marked Cartesian fibrations. Its unit is a Cartesian equivalence. Then $f$ is a Cartesian equivalence exactly when the maps $T(f)_s$ on the fibers over every vertex $s$ of $S$ are categorical equivalences. The functor taking $X$ to its family of fibers $(T(X)_s)_s$ preserves filtered colimits. In the product category of fiber diagrams, the componentwise categorical equivalences are closed under filtered colimits. Choose a regular cardinal large enough for the small generating families of categorical equivalences at all vertices; each family of equivalences is then a filtered colimit of tuples from the small families. Pulling this perfect class back along the fiber functor gives the assertion by Corollary A.2.6.12.

## Depends on

- [Cartesian equivalence of marked simplicial sets](quasi-categories-and-functors/cartesian-equivalence-of-marked-simplicial-sets.md)
- [Perfect morphism class](../../../homotopical-algebra/model-category-development/model-structure-recognition/perfect-morphism-class.md)

## Proof depends on

- [Finite generators give a filtered-continuous Cartesian replacement](finite-filtered-continuous-cartesian-replacement.md)
- [Cartesian equivalence between natural fibrant markings is fibrewise equivalence](cartesian-equivalence-fibrant-fibre-criterion.md)
- [Categorical equivalences of simplicial sets form a perfect class](../../../homotopical-algebra/model-category-development/model-structure-recognition/categorical-equivalences-perfect.md)
- [Filtered-continuous inverse images of perfect classes are perfect](../../../homotopical-algebra/model-category-development/model-structure-recognition/perfect-class-inverse-image.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press(2009), corrected author edition 2August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proof of Proposition 3.1.3.7, step(1), final fibrewise/perfect-class argument.
