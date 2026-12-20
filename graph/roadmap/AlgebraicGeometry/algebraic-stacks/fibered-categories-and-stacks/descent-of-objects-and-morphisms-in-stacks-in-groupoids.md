# Descent of objects and morphisms in stacks in groupoids

A category over a site $\mathcal{C}$ is a stack in groupoids (fibered in groupoids, with $\underline{\mathrm{Isom}}$-sheaves and effective descent for objects) if and only if it is a stack over $\mathcal{C}$ whose fiber categories are groupoids.

Let $\mathcal{C}$ be a site with fiber products and let $p \colon \mathcal{S} \to \mathcal{C}$ be a category fibered in groupoids. For any $U \in \operatorname{Ob}(\mathcal{C})$ and $x, y \in \operatorname{Ob}(\mathcal{S}_U)$, the presheaf $\underline{\mathrm{Isom}}_U(x, y)$ on $\mathcal{C}/U$ sends $(f \colon V \to U)$ to $\operatorname{Mor}_{\mathcal{S}_V}(f^* x, f^* y)$. For a covering $\mathcal{U} = \{U_i \to U\}_{i \in I}$, a **descent datum** $(x_i, \varphi_{ij})$ consists of objects $x_i \in \operatorname{Ob}(\mathcal{S}_{U_i})$ and isomorphisms $\varphi_{ij} \colon \mathrm{pr}_0^* x_i \to \mathrm{pr}_1^* x_j$ in $\mathcal{S}_{U_i \times_U U_j}$ satisfying, on $U_i \times_U U_j \times_U U_k$,

$$\mathrm{pr}_{02}^* \varphi_{ik} = \mathrm{pr}_{12}^* \varphi_{jk} \circ \mathrm{pr}_{01}^* \varphi_{ij}.$$

**Lemma.** The following conditions on a category $p \colon \mathcal{S} \to \mathcal{C}$ over $\mathcal{C}$ are equivalent:

1. $\mathcal{S}$ is a **stack in groupoids** over $\mathcal{C}$: it is fibered in groupoids, $\underline{\mathrm{Isom}}_U(x, y)$ is a sheaf on $\mathcal{C}/U$ for all $U, x, y$ (descent of morphisms, i.e., $\mathcal{S}$ is a **prestack**), and every descent datum $(x_i, \varphi_{ij})$ relative to every covering $\mathcal{U}$ of $\mathcal{C}$ is effective (descent of objects);
2. $\mathcal{S}$ is a stack over $\mathcal{C}$ (for every covering $\mathcal{U}$ of $U$, the canonical functor $\mathcal{S}_U \to \mathrm{DD}(\mathcal{S}, \mathcal{U})$ is an equivalence) and every fiber $\mathcal{S}_U$ is a groupoid.

## Depends on

- [Characterization of categories fibered in groupoids](category-fibered-in-groupoids-characterization.md)
- [Stack In Groupoids](../fppf-stacks-atlases-and-small-sites/fppf-stacks/stack-in-groupoids.md)
- [Grothendieck topologies](../../../CategoryTheory/sites-and-sheaves/grothendieck-topologies-and-coverages/grothendieck-topology.md)
- [The sheaf of morphisms between two sheaves](../../../CategoryTheory/sites-and-sheaves/sheaf-of-morphisms-of-sheaves.md)

## Proof depends on

- [Characterization of categories fibered in groupoids](category-fibered-in-groupoids-characterization.md)
- [Stack In Groupoids](../fppf-stacks-atlases-and-small-sites/fppf-stacks/stack-in-groupoids.md)
- [The sheaf of morphisms between two sheaves](../../../CategoryTheory/sites-and-sheaves/sheaf-of-morphisms-of-sheaves.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Definition ([Tag 026B](https://stacks.math.columbia.edu/tag/026B)), Definition ([Tag 026E](https://stacks.math.columbia.edu/tag/026E)), Definition ([Tag 02ZI](https://stacks.math.columbia.edu/tag/02ZI)), and Lemma ([Tag 02ZJ](https://stacks.math.columbia.edu/tag/02ZJ)).
- A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, §4.1.2, Definition 4.6, pp. 75–77.
