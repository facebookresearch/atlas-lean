# Site characterisations of stable local connectedness

Let $p:\mathcal E\to\mathbf{Set}$ be a bounded geometric morphism. The following are
equivalent:

1. $p$ is stably locally connected;
2. $\mathcal E$ has a locally connected small site of definition $(\mathcal C,J)$ in which
   $\mathcal C$ has finite products;
3. $\mathcal E$ has a locally connected small site of definition $(\mathcal C,J)$ in which
   $\mathcal C^{\mathrm{op}}$ is sifted.

A category $\mathcal K$ is **sifted** if it is nonempty and its diagonal
$\Delta:\mathcal K\to\mathcal K\times\mathcal K$ is final: for each pair $(A,B)$ the
comma category $((A,B)\downarrow\Delta)$ is connected. The sifted condition in part 3 is
on $\mathcal C^{\mathrm{op}}$, not $\mathcal C$.

On a locally connected site, constant presheaves are sheaves and $p_!$ is the restriction
of the presheaf colimit functor. Finite products in $\mathcal C$ imply siftedness of its
opposite, and sifted colimits of sets commute with finite products. These are the product
comparisons in the proof. No finite-limit or subcanonical-site hypothesis is imposed,
and no relative-base extension is asserted here.

## Depends on

- [Locally connected sites](locally-connected-site.md)
- [Geometric morphism](../connectedness-properties-of-geometric-morphisms/geometric-morphism.md)
- [Stably locally connected geometric morphism](../../cohesion/punctual-local-connectedness/stably-locally-connected-geometric-morphism.md)
- [Connected category](../../../examples-of-categories/connected-category.md)

## Proof depends on

- [Site characterisations of local connectedness](locally-connected-iff-site.md)

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, Proposition 1.3, its proof, and the preceding definition of
  siftedness. [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
- Mathlib at the pinned revision, [`CategoryTheory.IsSifted`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Sifted.lean#L57 "CategoryTheory.IsSifted")
  and [`CategoryTheory.IsSifted.colim_preservesFiniteProducts_of_isSifted`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Sifted.lean#L214 "CategoryTheory.IsSifted.colim_preservesFiniteProducts_of_isSifted"),
  for the sifted-category condition and the set-colimit fact.
