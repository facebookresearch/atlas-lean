# Homotopy Pullback hom ext

Let $f \colon X \to B$ and $g \colon Y \to B$ be morphisms of `TopCat.{u}`. Their [homotopy pullback](homotopy-pullback.md) $X \times^h_B Y$ is the pullback in `TopCat` of $f \times g \colon X \times Y \to B \times B$ along the [endpoint map](path-endpoints.md) $PB \to B \times B$, where $PB$ is the compact-open [path object](path-object.md) of $B$. Thus a point is a triple $(x, y, \gamma)$ with $\gamma$ a path in $B$ from $f(x)$ at time $0$ to $g(y)$ at time $1$. Two morphisms $a, b \colon W \to X \times^h_B Y$ from any object $W$ of `TopCat.{u}` are equal as soon as they have equal composites with the [left](homotopy-pullback-left.md), [right](homotopy-pullback-right.md) and [path](homotopy-pullback-path.md) projections.

## Sources

- [`TopCat.homotopyPullback_hom_ext`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Category/TopCat/HomotopyPullback.lean#L154).
