# Baire topological vector spaces are seminorm-barrelled

For a topological vector space over a nontrivially normed field, with continuous addition and multiplication by fixed scalars, the Baire property implies that every lower semicontinuous seminorm is continuous. In particular every real or complex Fréchet space is classically barrelled.

## Proof sketch

The closed integer-radius balls of a lower semicontinuous seminorm cover E. Baire gives one ball with interior; subtract an interior point to obtain a zero-neighborhood on which the seminorm is bounded. The seminorm continuity criterion then applies. The Fréchet consequence uses the complete-metrizable Baire theorem and the barrel comparison.

## Depends on

- [The seminorm criterion for barrelledness](seminorm-barrelled-space.md)
- [Fréchet spaces](../foundations/frechet-space.md)

## Proof depends on

- [Baire category theorem for completely pseudometrizable spaces](../../../../../../Topology/general-topology/baire-category-theorem.md)
- [Classical barrels and the seminorm criterion agree](barrel-seminorm-characterization.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Barrelled.lean), BaireSpace.instBarrelledSpace, lines120–153.
