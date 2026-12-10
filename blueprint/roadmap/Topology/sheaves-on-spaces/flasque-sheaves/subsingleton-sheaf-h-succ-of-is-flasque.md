# Flasque sheaves are acyclic

Let $X$ be a topological space, an object of `TopCat.{u}`, and consider sheaves of abelian groups on $X$ (sheaves on the site of open sets of $X$ with values in `AddCommGrpCat.{u}`). A sheaf is *flasque* when every restriction map $F(U) \to F(V)$, for open sets $V \subseteq U$, is surjective ([`TopCat.Sheaf.IsFlasque`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Flasque.lean#L68 "TopCat.Sheaf.IsFlasque")). Cohomology $H^n(F)$ is [`CategoryTheory.Sheaf.H`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean#L56 "CategoryTheory.Sheaf.H"), the group $\mathrm{Ext}^n(\mathbb{Z}, F)$. For every flasque sheaf $F$ of abelian groups on $X$ and every $n \ge 0$, $H^{n+1}(F) = 0$.

## Sources

- [`MathlibExt.Topology.Sheaves.subsingleton_sheafH_succ_of_isFlasque`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Sheaves/FlasqueAcyclic.lean#L430).
