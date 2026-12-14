# Limit-preserving categories fibered in groupoids

Let $S$ be a scheme and let $\mathcal{X}$ be a category fibered in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$. For an $S$-scheme $V$, write $\mathcal{X}_V$ for the fiber category over $V$.

The category $\mathcal{X}$ is **limit preserving** if, for every directed inverse system $(T_i)$ of affine schemes over $S$ with affine limit $T=\varprojlim_i T_i$, the canonical functor

$$
\varinjlim_i \mathcal{X}_{T_i}
\longrightarrow
\mathcal{X}_T
$$

is an equivalence of categories. The index $i$ ranges over the directed indexing set of the system.

## Depends on

- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, Definition [Tag 07XL](https://stacks.math.columbia.edu/tag/07XL).
