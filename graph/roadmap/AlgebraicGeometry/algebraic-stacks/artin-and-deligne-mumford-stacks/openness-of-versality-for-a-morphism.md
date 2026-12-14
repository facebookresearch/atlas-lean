# Openness of versality for a morphism

Let $S$ be a locally Noetherian scheme and let $f \colon \mathcal{X} \to \mathcal{Y}$ be a $1$-morphism of categories fibered in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$.

A point $u$ of a scheme $V$ is a **finite-type point** if the canonical morphism $\operatorname{Spec}(\kappa(u)) \to V$ is of finite type, where $\kappa(u)$ is the residue field at $u$.

The morphism $f$ satisfies **openness of versality** if, for every scheme $U$ locally of finite type over $S$ and every object $y$ of $\mathcal{Y}$ over $U$, the category

$$
(\mathrm{Sch}/U)_{\mathrm{fppf}} \times_{\mathcal{Y}} \mathcal{X}
$$

satisfies openness of versality. The fiber product uses the morphism induced by $y$ and the morphism $f$.

## Depends on

- [The 2-Yoneda lemma for fibered categories](../fibered-categories-and-stacks/two-yoneda-lemma-for-fibered-categories.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Versality at a finite-type point](versality-at-a-finite-type-point.md)
- [Openness of versality for a category](openness-of-versality-for-a-category.md)

## Expansion

Proof steps:

- Construct fiber products of categories fibered in groupoids over the base site.
- State the $2$-Yoneda correspondence that associates a $1$-morphism to an object.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, [Tag 07XQ](https://stacks.math.columbia.edu/tag/07XQ).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Morphisms*, Definition [Tag 02J1](https://stacks.math.columbia.edu/tag/02J1).
