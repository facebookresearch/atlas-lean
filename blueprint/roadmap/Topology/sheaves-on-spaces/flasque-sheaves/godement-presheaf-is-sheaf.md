# Godement Presheaf is Sheaf

Let $X$ be a topological space, an object of `TopCat.{u}`, and $F$ a sheaf of abelian groups on $X$. The [Godement presheaf](godement-presheaf.md) $U \mapsto \prod_{x \in U} F_x$ satisfies the sheaf condition for every open cover of every open subset of $X$: families of stalk elements that agree on overlaps glue uniquely.

## Sources

- [`MathlibExt.Topology.Sheaves.godementPresheaf_isSheaf`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Sheaves/Godement.lean#L119).
