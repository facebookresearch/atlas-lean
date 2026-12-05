# Vanishing of `H¹` from surjectivity on sections

Let $X$ be a topological space, an object of `TopCat.{u}`, and consider sheaves of abelian groups on $X$ (sheaves on the site of open sets of $X$ with values in `AddCommGrpCat.{u}`). A sheaf is *flasque* when every restriction map $F(U) \to F(V)$, for open sets $V \subseteq U$, is surjective ([`TopCat.Sheaf.IsFlasque`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Flasque.lean#L68 "TopCat.Sheaf.IsFlasque")). Cohomology $H^n(F)$ is [`CategoryTheory.Sheaf.H`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean#L56 "CategoryTheory.Sheaf.H"), the group $\mathrm{Ext}^n(\mathbb{Z}, F)$. Let $0 \to X_1 \to X_2 \xrightarrow{\,g\,} X_3 \to 0$ be a short exact sequence of abelian sheaves on $X$ such that $H^1(X_2) = 0$ and $g$ is surjective on global sections, $g_X \colon X_2(X) \to X_3(X)$. Then $H^1(X_1) = 0$.

## Sources

- [`MathlibExt.Topology.Sheaves.subsingleton_sheafH_one_of_gammaSurjective`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Sheaves/FlasqueAcyclic.lean#L201).
