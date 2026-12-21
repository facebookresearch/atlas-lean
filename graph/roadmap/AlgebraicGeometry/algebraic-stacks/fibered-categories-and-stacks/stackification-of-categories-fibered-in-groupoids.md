# Stackification of categories fibered in groupoids

Every category fibered in groupoids $p \colon \mathcal{S} \to \mathcal{C}$ over a site $\mathcal{C}$ admits a stackification $G \colon \mathcal{S} \to \mathcal{S}'$ into a stack in groupoids that sheafifies morphism presheaves, is locally essentially surjective, and extends every 1-morphism to a stack in groupoids.

Let $\mathcal{C}$ be a site and let $p \colon \mathcal{S} \to \mathcal{C}$ be a category fibered in groupoids over $\mathcal{C}$.

**Theorem (Existence and universal property of stackification).** There exist a stack in groupoids $p' \colon \mathcal{S}' \to \mathcal{C}$ and a $1$-morphism $G \colon \mathcal{S} \to \mathcal{S}'$ of categories fibered in groupoids over $\mathcal{C}$ satisfying:

1. (**Sheafification of morphism presheaves**) For every $U \in \operatorname{Ob}(\mathcal{C})$ and any $x, y \in \operatorname{Ob}(\mathcal{S}_U)$, the map $\mathrm{Isom}_U(x, y) \to \mathrm{Isom}_U(G(x), G(y))$ induced by $G$ identifies the target with the sheafification of the source on $\mathcal{C}/U$.
2. (**Local essential surjectivity**) For every $U \in \operatorname{Ob}(\mathcal{C})$ and every $x' \in \operatorname{Ob}(\mathcal{S}'_U)$, there exists a covering $\{U_i \to U\}_{i \in I}$ in $\mathcal{C}$ such that each restriction $x'|_{U_i}$ lies in the essential image of $G \colon \mathcal{S}_{U_i} \to \mathcal{S}'_{U_i}$.
3. (**Universal property**) Given any stack in groupoids $q \colon \mathcal{X} \to \mathcal{C}$ and any $1$-morphism $F \colon \mathcal{S} \to \mathcal{X}$ of categories over $\mathcal{C}$, there exists a $1$-morphism $H \colon \mathcal{S}' \to \mathcal{X}$ making the triangle $H \circ G \Rightarrow F$ $2$-commute (`Tag 0436`; see also Laumon–Moret-Bailly Lemma 3.2 for uniqueness of the associated stack up to equivalence).

The construction proceeds in two steps: first replacing morphism presheaves by their sheafifications (forming the associated prestack), and then passing to categories of descent data over coverings in $\mathcal{C}$.

## Depends on

- [Descent of objects and morphisms in stacks in groupoids](descent-of-objects-and-morphisms-in-stacks-in-groupoids.md)
- [Equivalence criteria for categories fibered in groupoids and stacks](equivalence-criteria-for-stacks-in-groupoids.md)
- [Grothendieck topologies](../../../CategoryTheory/sites-and-sheaves/grothendieck-topologies-and-coverages/grothendieck-topology.md)

## Proof depends on

- [Descent of objects and morphisms in stacks in groupoids](descent-of-objects-and-morphisms-in-stacks-in-groupoids.md)
- [Equivalence criteria for categories fibered in groupoids and stacks](equivalence-criteria-for-stacks-in-groupoids.md)
- [The sheaf of morphisms between two sheaves](../../../CategoryTheory/sites-and-sheaves/sheaf-of-morphisms-of-sheaves.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 02ZN](https://stacks.math.columbia.edu/tag/02ZN)), Lemma ([Tag 0435](https://stacks.math.columbia.edu/tag/0435)), Lemma ([Tag 02ZP](https://stacks.math.columbia.edu/tag/02ZP)), and Lemma ([Tag 0436](https://stacks.math.columbia.edu/tag/0436)).
- G. Laumon and L. Moret-Bailly, [*Champs algébriques*](https://doi.org/10.1007/978-3-540-24899-6), Ergebnisse der Math. 39, Springer, 2000, Lemma 3.2, pp. 18–20.
