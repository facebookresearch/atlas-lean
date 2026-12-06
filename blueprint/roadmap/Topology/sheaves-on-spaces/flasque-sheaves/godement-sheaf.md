# Godement Sheaf

Let $X$ be a topological space, an object of `TopCat.{u}`, and $F$ a sheaf of abelian groups on $X$ (values in `AddCommGrpCat.{u}`), with stalks $F_x$. Its Godement sheaf $\mathcal{G}(F)$ has as sections over an open set $U$ all families $(s_x)_{x \in U}$ with $s_x \in F_x$, with no continuity condition, and restriction restricts the index set; the Godement unit $F \to \mathcal{G}(F)$ sends a section to its family of germs. This page is the sheaf $\mathcal{G}(F)$, the [Godement presheaf](godement-presheaf.md) with [its sheaf property](godement-presheaf-is-sheaf.md): the sheaf of all, possibly discontinuous, sections of the stalk space of $F$.

## Sources

- [`MathlibExt.Topology.Sheaves.godementSheaf`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Sheaves/Godement.lean#L147).
