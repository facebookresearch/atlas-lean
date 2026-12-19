# Equivalence criteria for categories fibered in groupoids and stacks

A 1-morphism $G \colon \mathcal{S} \to \mathcal{S}'$ of categories fibered in groupoids over $\mathcal{C}$ is an equivalence over $\mathcal{C}$ if and only if each fiber functor $G_U \colon \mathcal{S}_U \to \mathcal{S}'_U$ is an equivalence of groupoids, and being a stack in groupoids is invariant under equivalence.

Let $\mathcal{C}$ be a category, let $p \colon \mathcal{S} \to \mathcal{C}$ and $p' \colon \mathcal{S}' \to \mathcal{C}$ be categories fibered in groupoids, and let $G \colon \mathcal{S} \to \mathcal{S}'$ be a functor over $\mathcal{C}$ (so $p' \circ G = p$).

**Lemma.**

1. The functor $G \colon \mathcal{S} \to \mathcal{S}'$ is an equivalence in the $2$-category of categories over $\mathcal{C}$ (meaning there exist a functor $H \colon \mathcal{S}' \to \mathcal{S}$ over $\mathcal{C}$ and $2$-isomorphisms $G \circ H \Rightarrow \mathrm{id}_{\mathcal{S}'}$ and $H \circ G \Rightarrow \mathrm{id}_{\mathcal{S}}$ over $\mathrm{id}_{\mathcal{C}}$) if and only if for every $U \in \operatorname{Ob}(\mathcal{C})$ the induced functor on fiber groupoids $G_U \colon \mathcal{S}_U \to \mathcal{S}'_U$ is an equivalence of categories.
2. When $\mathcal{C}$ is a site, if $\mathcal{S}$ and $\mathcal{S}'$ are equivalent categories over $\mathcal{C}$, then $\mathcal{S}$ is a stack in groupoids over $\mathcal{C}$ if and only if $\mathcal{S}'$ is a stack in groupoids over $\mathcal{C}$.

## Depends on

- [Characterization of categories fibered in groupoids](category-fibered-in-groupoids-characterization.md)
- [Hom](../fppf-stacks-atlases-and-small-sites/fppf-stacks/hom.md)
- [Is Fiberwise Equiv](../fppf-stacks-atlases-and-small-sites/fppf-stacks/is-fiberwise-equiv.md)

## Proof depends on

- [Characterization of categories fibered in groupoids](category-fibered-in-groupoids-characterization.md)
- [Hom](../fppf-stacks-atlases-and-small-sites/fppf-stacks/hom.md)
- [Is Fiberwise Equiv](../fppf-stacks-atlases-and-small-sites/fppf-stacks/is-fiberwise-equiv.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 003Z](https://stacks.math.columbia.edu/tag/003Z)) and Lemma ([Tag 042X](https://stacks.math.columbia.edu/tag/042X)).
- A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, Proposition 3.36, p. 62.
