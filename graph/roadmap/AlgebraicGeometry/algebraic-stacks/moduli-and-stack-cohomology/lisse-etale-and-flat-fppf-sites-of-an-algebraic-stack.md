# Lisse-étale and flat-fppf sites of an algebraic stack

The lisse-étale site $\mathcal{X}_{\mathrm{lis\text{-}et}}$ of an algebraic stack $\mathcal{X}$ is the full subcategory of smooth morphisms $U \to \mathcal{X}$ from schemes endowed with étale coverings, and the flat-fppf site $\mathcal{X}_{\mathrm{flat,fppf}}$ is the full subcategory of flat morphisms $U \to \mathcal{X}$ endowed with fppf coverings.

Let $\mathcal{X}$ be an algebraic stack over a base scheme $S$. Endow the underlying category $\mathcal{X}$ with the big étale topology $\mathcal{X}_{\mathrm{et}}$ (respectively, the big fppf topology $\mathcal{X}_{\mathrm{fppf}}$), where coverings are families $\{x_i \to x\}_{i \in I}$ whose underlying scheme morphisms $\{U_i \to U\}_{i \in I}$ form an étale (respectively, fppf) covering, and structure sheaf $\mathcal{O}_{\mathcal{X}}(U \to \mathcal{X}) = \mathcal{O}_U(U)$.

**Definition (Lisse-étale and flat-fppf sites).**

**Lisse-étale site.** The **lisse-étale site** $\mathcal{X}_{\mathrm{lis\text{-}et}}$ is the full subcategory of $\mathcal{X}$ on objects $x \in \mathrm{Ob}(\mathcal{X}_U)$ such that $x \colon U \to \mathcal{X}$ is smooth, with étale coverings and restricted structure sheaf

$$\mathcal{O}_{\mathcal{X}_{\mathrm{lis\text{-}et}}} = \mathcal{O}_{\mathcal{X}}\big|_{\mathcal{X}_{\mathrm{lis\text{-}et}}}.$$

**Flat-fppf site.** The **flat-fppf site** $\mathcal{X}_{\mathrm{flat,fppf}}$ is the full subcategory of $\mathcal{X}$ on objects $x \colon U \to \mathcal{X}$ that are flat, with fppf coverings and restricted structure sheaf

$$\mathcal{O}_{\mathcal{X}_{\mathrm{flat,fppf}}} = \mathcal{O}_{\mathcal{X}}\big|_{\mathcal{X}_{\mathrm{flat,fppf}}}.$$

## Depends on

- [Small and big étale sites of an algebraic space](../algebraic-spaces/small-and-big-etale-sites-of-an-algebraic-space.md)
- [Properties of morphisms of algebraic stacks smooth-local on source and target](../artin-and-deligne-mumford-stacks/properties-of-morphisms-smooth-local-on-source-and-target.md)
- [Native Site Category](../fppf-stacks-atlases-and-small-sites/representable-stack-fppf-sites/native-site-category.md)

## Proof depends on

- [Small and big étale sites of an algebraic space](../algebraic-spaces/small-and-big-etale-sites-of-an-algebraic-space.md)
- [Properties of morphisms of algebraic stacks smooth-local on source and target](../artin-and-deligne-mumford-stacks/properties-of-morphisms-smooth-local-on-source-and-target.md)
- [Smooth groupoid presentation of an algebraic stack](../artin-and-deligne-mumford-stacks/smooth-groupoid-presentation-of-an-algebraic-stack.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Definition ([Tag 0787](https://stacks.math.columbia.edu/tag/0787)).
- M. C. Olsson, [*Sheaves on Artin stacks*](https://doi.org/10.1515/CRELLE.2007.012), J. Reine Angew. Math. 603 (2007), 55–112.
- G. Laumon and L. Moret-Bailly, [*Champs algébriques*](https://doi.org/10.1007/978-3-540-24899-6), Ergebnisse der Math. 39, Springer, 2000, Ch. 12.
