# Strong formal effectiveness implies openness of versality

Let $S$ be a locally Noetherian scheme and let $\mathcal{X}$ be a [category fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md) over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$. Assume:

1. the diagonal $\Delta\colon\mathcal{X}\to\mathcal{X}\times\mathcal{X}$ is [representable by algebraic spaces](representable-diagonal-characterizations-for-stacks.md);
2. $\mathcal{X}$ has the [strong Rim–Schlessinger condition $(\mathrm{RS}^*)$](rim-schlessinger-condition-for-algebraic-stacks.md);
3. $\mathcal{X}$ is [limit preserving](artins-criterion-for-algebraicity-of-stacks.md); and
4. for every affine open $\operatorname{Spec}(\Lambda)\subset S$, every inverse system $(R_n)$ of $\Lambda$-algebras with surjective transition maps such that $\operatorname{Ker}(R_m\to R_n)$ is an ideal of square zero for all $m\geq n$, and every system $(\xi_n)$ of objects of $\mathcal{X}$ lying over the system $(\operatorname{Spec}(R_n))$, there is an object $\xi$ of $\mathcal{X}$ over $\operatorname{Spec}(\lim_n R_n)$ whose restriction to $\operatorname{Spec}(R_n)$ gives the system $(\xi_n)$.

**Lemma.** Then $\mathcal{X}$ satisfies [openness of versality](artins-criterion-for-algebraicity-of-stacks.md).

## Expansion

- Define a locally Noetherian scheme (Properties, Definition 01OV).
- Prove Artin's Axioms, Lemma [Tag 0CXU](https://stacks.math.columbia.edu/tag/0CXU).

## Depends on

- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)
- [Artin's criterion for algebraicity of stacks](artins-criterion-for-algebraicity-of-stacks.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Artin's Axioms*, Lemma ([Tag 0CXU](https://stacks.math.columbia.edu/tag/0CXU)).
