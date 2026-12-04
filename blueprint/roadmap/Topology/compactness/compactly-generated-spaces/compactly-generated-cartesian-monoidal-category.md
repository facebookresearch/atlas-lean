# The Cartesian monoidal structure on compactly generated spaces

The category $\mathsf{CG}_u$ has the Cartesian monoidal structure with tensor $X\otimes Y=X\times_kY$ and one-point unit. Its associator is $((x,y),z)\mapsto(x,(y,z))$, its unitors delete the one-point coordinate, and its symmetry swaps the two coordinates. These maps are homeomorphisms for the k-product topologies and satisfy the pentagon, triangle and symmetry laws.

## Proof sketch

Choose the k-product binary cones and the terminal-point cone just constructed. Apply the native Cartesian-monoidal constructor from chosen finite products. Its associator and unitors are characterized by their projections, giving the displayed coordinate formulas. Product uniqueness proves the coherence diagrams, and the coordinate swap gives the canonical symmetry. This constructs the missing monoidal structure on the native compactly generated category; ordinary TopCat products alone do not provide its tensor.

## Depends on

- [Compactly generated category](compactly-generated-category.md)
- [Kified product](kified-product.md)

## Proof depends on

- [K product universal property](k-product-universal-property.md)
- [Cartesian monoidal from chosen products](../../../CategoryTheory/enriched-categories/topological-categories/cartesian-monoidal-from-chosen-products.md)

## Sources

- R. M. Vogt, Convenient categories of topological spaces for homotopy theory, Archiv der Mathematik 22 (1971), 545–555. — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Vogt71.pdf), Theorem 2.1 and Theorem 3.6, pp. 548–551.
- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean), CategoryTheory.CartesianMonoidalCategory.ofChosenFiniteProducts; lines 180–217; canonical symmetry lines 465–476.
