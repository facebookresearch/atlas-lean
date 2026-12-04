# Path components preserve k-products

For $X,Y\in\mathsf{CG}_u$, the projections give a natural bijection

$$
\pi_0(X\times_kY)\cong\pi_0X\times\pi_0Y,
\qquad [(x,y)]\longmapsto([x],[y]).
$$

The path-component set of the one-point space is a singleton. These identifications respect associators, unitors and the coordinate swap.

## Proof sketch

Projection of a path gives the two coordinate paths. Conversely two coordinate paths combine by the native product-path construction to a path into the ordinary product, which remains a path into its k-generation. Thus two pairs are path equivalent exactly when their coordinates are path equivalent. Quotient induction gives the bijection and proves its naturality and coherence by the coordinate formulas.

## Depends on

- [Path component quotient](path-component-quotient.md)
- [Kified product](kified-product.md)
- [Path components functor](path-components-functor.md)

## Proof depends on

- [Kification preserves paths](kification-preserves-paths.md)
- [K product universal property](k-product-universal-property.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Connected/PathConnected.lean), Joined.prod; lines 648–652; pathComponent_prod lines 660–666.
- R. M. Vogt, Convenient categories of topological spaces for homotopy theory, Archiv der Mathematik 22 (1971), 545–555. — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Vogt71.pdf), Proposition 1.2(c), p. 546.
