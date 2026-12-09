# Compatibility of stackification with 2-fiber products and inertia

Stackification of categories fibered in groupoids over a site $\mathcal{C}$ preserves 2-fiber products and commutes with the formation of the inertia fibered category.

Let $\mathcal{C}$ be a site, and write $\mathcal{S} \mapsto \mathcal{S}^{\mathrm{st}}$ for the stackification of a category fibered in groupoids over $\mathcal{C}$. Recall that the inertia fibered category $\mathcal{I}_{\mathcal{X}} \to \mathcal{C}$ of a category fibered in groupoids $\mathcal{X} \to \mathcal{C}$ has fiber over $U$ consisting of pairs $(x, \alpha)$ with $x \in \operatorname{Ob}(\mathcal{X}_U)$ and $\alpha \in \operatorname{Aut}_{\mathcal{X}_U}(x)$, and is equivalent to the $2$-fiber product

$$\mathcal{I}_{\mathcal{X}} \simeq \mathcal{X} \times_{\Delta, \mathcal{X} \times_{\mathcal{C}} \mathcal{X}, \Delta} \mathcal{X}.$$

**Lemma.**

**Commutation with 2-fiber products.** For any $1$-morphisms $f \colon \mathcal{X} \to \mathcal{Y}$ and $g \colon \mathcal{Z} \to \mathcal{Y}$ of categories fibered in groupoids over $\mathcal{C}$, the canonical $1$-morphism

$$(\mathcal{X} \times_{\mathcal{Y}} \mathcal{Z})^{\mathrm{st}} \longrightarrow \mathcal{X}^{\mathrm{st}} \times_{\mathcal{Y}^{\mathrm{st}}} \mathcal{Z}^{\mathrm{st}}$$

is an equivalence of stacks in groupoids over $\mathcal{C}$.

**Commutation with inertia.** For every category fibered in groupoids $\mathcal{X} \to \mathcal{C}$, the canonical $1$-morphism

$$(\mathcal{I}_{\mathcal{X}})^{\mathrm{st}} \longrightarrow \mathcal{I}_{\mathcal{X}^{\mathrm{st}}}$$

is an equivalence of stacks in groupoids over $\mathcal{C}$.

## Depends on

- [Stackification of categories fibered in groupoids](stackification-of-categories-fibered-in-groupoids.md)
- [Two-fiber products of stacks in groupoids](two-fiber-products-of-stacks-in-groupoids.md)

## Proof depends on

- [Stackification of categories fibered in groupoids](stackification-of-categories-fibered-in-groupoids.md)
- [Two-fiber products of stacks in groupoids](two-fiber-products-of-stacks-in-groupoids.md)
- [Equivalence criteria for categories fibered in groupoids and stacks](equivalence-criteria-for-stacks-in-groupoids.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 04Y2](https://stacks.math.columbia.edu/tag/04Y2)) and Lemma ([Tag 06NS](https://stacks.math.columbia.edu/tag/06NS)).
