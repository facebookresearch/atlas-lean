# Two-fiber products of stacks in groupoids

The 2-category of categories fibered in groupoids over a category $\mathcal{C}$ admits 2-fiber products, and when $\mathcal{C}$ is a site, the 2-fiber product of stacks in groupoids is again a stack in groupoids.

Let $f \colon \mathcal{X} \to \mathcal{S}$ and $g \colon \mathcal{Y} \to \mathcal{S}$ be $1$-morphisms of categories fibered in groupoids over a category $\mathcal{C}$. Form the explicit category $\mathcal{X} \times_{f, \mathcal{S}, g} \mathcal{Y}$ whose objects over $U \in \operatorname{Ob}(\mathcal{C})$ are triples $(x, y, \alpha)$ with $x \in \operatorname{Ob}(\mathcal{X}_U)$, $y \in \operatorname{Ob}(\mathcal{Y}_U)$, and an isomorphism $\alpha \colon f(x) \xrightarrow{\sim} g(y)$ in $\mathcal{S}_U$, and whose morphisms $(x, y, \alpha) \to (x', y', \alpha')$ over $h \colon U \to U'$ are pairs $(a \colon x \to x', b \colon y \to y')$ over $h$ satisfying $g(b) \circ \alpha = \alpha' \circ f(a)$.

**Lemma.**

1. The category $\mathcal{X} \times_{f, \mathcal{S}, g} \mathcal{Y}$ is fibered in groupoids over $\mathcal{C}$ and satisfies the universal property of the $2$-fiber product in the $(2,1)$-category of categories fibered in groupoids over $\mathcal{C}$.
2. If $\mathcal{C}$ is a site and $\mathcal{X}, \mathcal{Y}, \mathcal{S}$ are stacks in groupoids over $\mathcal{C}$, then $\mathcal{X} \times_{f, \mathcal{S}, g} \mathcal{Y}$ is a stack in groupoids over $\mathcal{C}$ and represents the $2$-fiber product in the $2$-category of stacks in groupoids over $\mathcal{C}$.

## Depends on

- [Characterization of categories fibered in groupoids](category-fibered-in-groupoids-characterization.md)
- [Stack In Groupoids](../fppf-stacks-atlases-and-small-sites/fppf-stacks/stack-in-groupoids.md)
- [Grothendieck topologies](../../../CategoryTheory/sites-and-sheaves/grothendieck-topologies-and-coverages/grothendieck-topology.md)

## Proof depends on

- [Characterization of categories fibered in groupoids](category-fibered-in-groupoids-characterization.md)
- [Stack In Groupoids](../fppf-stacks-atlases-and-small-sites/fppf-stacks/stack-in-groupoids.md)
- [Descent of objects and morphisms in stacks in groupoids](descent-of-objects-and-morphisms-in-stacks-in-groupoids.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 0041](https://stacks.math.columbia.edu/tag/0041)) and Lemma ([Tag 02ZL](https://stacks.math.columbia.edu/tag/02ZL)).
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, §3.4.13 and §4.6.
