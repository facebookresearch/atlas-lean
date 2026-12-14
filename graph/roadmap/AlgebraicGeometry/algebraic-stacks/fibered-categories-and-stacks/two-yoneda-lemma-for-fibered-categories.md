# The 2-Yoneda lemma for fibered categories

For any fibered category $p \colon \mathcal{S} \to \mathcal{C}$ and any object $U$ of $\mathcal{C}$, evaluation at $\mathrm{id}_U$ yields an equivalence $\mathrm{Mor}(\mathcal{C}/U, \mathcal{S}) \simeq \mathcal{S}_U$, and when $\mathcal{S}$ is fibered in groupoids this holds for all functors over $\mathcal{C}$.

Let $\mathcal{C}$ be a category, let $U \in \operatorname{Ob}(\mathcal{C})$, and let $\mathcal{C}/U \to \mathcal{C}$ be the slice category fibered in sets representing $U$.

**Theorem (2-Yoneda lemma).**

**General fibered categories.** For any fibered category $p \colon \mathcal{S} \to \mathcal{C}$, the evaluation functor

$$\operatorname{Mor}_{\mathrm{Fib}/\mathcal{C}}(\mathcal{C}/U, \mathcal{S}) \longrightarrow \mathcal{S}_U, \qquad G \longmapsto G(\mathrm{id}_U)$$

from the category of $1$-morphisms of fibered categories (cartesian functors over $\mathcal{C}$) to the fiber category $\mathcal{S}_U$ is an equivalence of categories.

**Categories fibered in groupoids.** If $p \colon \mathcal{S} \to \mathcal{C}$ is a category fibered in groupoids, every functor $\mathcal{C}/U \to \mathcal{S}$ over $\mathcal{C}$ is automatically cartesian, so the evaluation functor

$$\operatorname{Mor}_{\mathrm{Cat}/\mathcal{C}}(\mathcal{C}/U, \mathcal{S}) \longrightarrow \mathcal{S}_U, \qquad G \longmapsto G(\mathrm{id}_U)$$

is an equivalence of groupoids. Under a choice of pullbacks in $\mathcal{S}$, a quasi-inverse sends an object $x \in \operatorname{Ob}(\mathcal{S}_U)$ to the cartesian functor sending $(f \colon V \to U)$ to $f^* x$.

## Depends on

- [Characterization of categories fibered in groupoids](category-fibered-in-groupoids-characterization.md)
- [Yoneda lemma](../../../CategoryTheory/categories-and-functors/representable-functors-and-the-yoneda-lemma/yoneda-lemma.md)

## Proof depends on

- [Characterization of categories fibered in groupoids](category-fibered-in-groupoids-characterization.md)
- [Yoneda lemma](../../../CategoryTheory/categories-and-functors/representable-functors-and-the-yoneda-lemma/yoneda-lemma.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 0GWI](https://stacks.math.columbia.edu/tag/0GWI)) and Lemma ([Tag 004B](https://stacks.math.columbia.edu/tag/004B)).
- A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, §3.6.2, pp. 64–66.
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, §3.2, Lemma 3.2.2.
