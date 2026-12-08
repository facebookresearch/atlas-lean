# Godement Presheaf

Let $X$ be a topological space, an object of `TopCat.{u}`, and $F$ a sheaf of abelian groups on $X$, with stalks $F_x$. The Godement presheaf of $F$ assigns to an open set $U$ the abelian group $\prod_{x \in U} F_x$ of all families $(s_x)_{x \in U}$ with $s_x \in F_x$, under pointwise addition and with no continuity condition, and to an inclusion $V \subseteq U$ the map restricting a family to the points of $V$.

## Sources

- [`MathlibExt.Topology.Sheaves.godementPresheaf`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Sheaves/Godement.lean#L79).
