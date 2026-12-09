# Sheaf HOne Add Equiv Quotient Sections

Let $(C, J)$ be a site such that presheaves of abelian groups (`AddCommGrpCat.{w}`) on it can be sheafified and the category of abelian sheaves has Ext groups (in a universe `w′`). Sheaf cohomology $H^n(F)$ is [`CategoryTheory.Sheaf.H`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean#L56 "CategoryTheory.Sheaf.H"), the group $\mathrm{Ext}^n(\mathbb{Z}, F)$ in the category of abelian sheaves, where $\mathbb{Z}$ is the constant sheaf. Let $S \colon 0 \to X_1 \to X_2 \xrightarrow{\,g\,} X_3 \to 0$ be a short exact sequence of abelian sheaves, with connecting homomorphisms $\delta \colon H^n(X_3) \to H^{n+1}(X_1)$. Let $T$ be a terminal object of $C$, and write $X_i(T)$ for the group of sections of $X_i$ over $T$. If $H^1(X_2) = 0$, the [degree-zero connecting map](delta-zero.md) induces an isomorphism of abelian groups from $X_3(T)$ modulo its kernel onto $H^1(X_1)$; by [the kernel criterion](mem-ker-delta-zero-iff.md) that kernel is the image of $g_T \colon X_2(T) \to X_3(T)$.

## Sources

- [`MathlibExt.Topology.Sheaves.sheafHOneAddEquivQuotientSections`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Sheaves/FlasqueAcyclic.lean#L160).
