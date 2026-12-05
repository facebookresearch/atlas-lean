# Flasque Shift Resolution

Let $X$ be a topological space, an object of `TopCat.{u}`, and consider sheaves of abelian groups on $X$ (sheaves on the site of open sets of $X$ with values in `AddCommGrpCat.{u}`). A sheaf is *flasque* when every restriction map $F(U) \to F(V)$, for open sets $V \subseteq U$, is surjective ([`TopCat.Sheaf.IsFlasque`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Flasque.lean#L68 "TopCat.Sheaf.IsFlasque")). Cohomology $H^n(F)$ is [`CategoryTheory.Sheaf.H`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean#L56 "CategoryTheory.Sheaf.H"), the group $\mathrm{Ext}^n(\mathbb{Z}, F)$. A *flasque shift resolution* of a sheaf $F$ of abelian groups on $X$ is a sequence of short exact sequences $0 \to A_n \to M_n \xrightarrow{\,g_n\,} A_{n+1} \to 0$ ($n \ge 0$) of abelian sheaves with $A_0 = F$, each third term equal to the first term of the next sequence, each $M_n$ flasque, and each $g_n$ surjective on global sections $M_n(X) \to A_{n+1}(X)$.

## Sources

- [`MathlibExt.Topology.Sheaves.FlasqueShiftResolution`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Sheaves/FlasqueAcyclic.lean#L458).
