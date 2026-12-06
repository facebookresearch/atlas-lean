# Category of sheaves on a site

Let $\mathcal C$ and $\mathcal A$ be categories and let $J$ be a Grothendieck topology
on $\mathcal C$. The category $\operatorname{Sh}(\mathcal C,J;\mathcal A)$ is the full
subcategory of $[\mathcal C^{\mathrm{op}},\mathcal A]$ consisting of presheaves $P$ such
that, for every object $E\in\mathcal A$, the set-valued presheaf

$$
U\longmapsto\operatorname{Hom}_{\mathcal A}(E,P(U))
$$

is a sheaf for $J$. Morphisms are natural transformations between these presheaves;
identities and composition are inherited from the presheaf category. No completeness,
concreteness or abelian structure on $\mathcal A$ is required.

For $\mathcal A=\mathbf{Set}$ this is the category of set-valued sheaves on the site.

## Sources

- Mathlib, [`CategoryTheory.Sheaf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Sheaf.lean#L297 "CategoryTheory.Sheaf"),
  `Mathlib.CategoryTheory.Sites.Sheaf`; the sheaf predicate is defined at lines 72–76.
