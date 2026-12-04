# Site characterisations of stable local connectedness

Let $p:\mathcal E\to\mathbf{Set}$ be a bounded geometric morphism. The following are
equivalent:

1. $p$ is stably locally connected;
2. $\mathcal E$ admits a locally connected small site of definition whose category has
   finite products;
3. $\mathcal E$ admits a locally connected small site of definition whose opposite
   category is sifted.

Sifted means nonempty with final diagonal. The condition is on $\mathcal C^{\mathrm{op}}$,
not $\mathcal C$. On such a locally connected site, constant presheaves are sheaves and
$p_!$ is the restriction of presheaf colimit. Sifted colimits of sets commute with finite
products. No subcanonicity or arbitrary-relative-base extension is asserted.

## Depends on

- [Locally connected site](locally-connected-site.md)
- [Bounded geometric morphism](../connectedness-properties-of-geometric-morphisms/bounded-geometric-morphism.md)
- [Stably locally connected geometric morphism](../../cohesion/punctual-local-connectedness/stably-locally-connected-geometric-morphism.md)
- [Connected category](../../../examples-of-categories/connected-category.md)

## Proof depends on

- [Site criterion for local connectedness](locally-connected-iff-site.md)
- [Site criterion for connected local connectedness](connected-locally-connected-iff-site.md)

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, TAC 25 (2011), 51–63,
  Proposition 1.3 and the preceding siftedness definition.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
- Mathlib at the pinned revision, [`CategoryTheory.IsSifted`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Sifted.lean#L57 "CategoryTheory.IsSifted")
  and [`CategoryTheory.IsSifted.colim_preservesFiniteProducts_of_isSifted`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Sifted.lean#L214 "CategoryTheory.IsSifted.colim_preservesFiniteProducts_of_isSifted"),
  for the contextual sifted-category and set-colimit facts.
