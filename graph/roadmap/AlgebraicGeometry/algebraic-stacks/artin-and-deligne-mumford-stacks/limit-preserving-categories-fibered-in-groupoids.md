# Limit-preserving categories fibered in groupoids

Fix a base scheme $S$ and a category fibered in groupoids $\mathcal{X}$ over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$, writing $\mathcal{X}_V$ for its fiber category over an $S$-scheme $V$.

We call $\mathcal{X}$ *limit preserving* when, whenever an affine $S$-scheme $T = \varprojlim_i T_i$ is presented as the limit of a directed inverse system $(T_i)$ of affine $S$-schemes, the induced functor from the filtered colimit of fiber categories

$$
\varinjlim_i \mathcal{X}_{T_i} \longrightarrow \mathcal{X}_T
$$

is an [equivalence of categories](../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md).

## Depends on

- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Equivalence of categories](../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)

## Proof depends on

None.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, Definition [Tag 07XL](https://stacks.math.columbia.edu/tag/07XL).
