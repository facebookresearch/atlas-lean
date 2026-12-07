# Homotopy Pullback Path eval One

Let $f \colon X \to B$ and $g \colon Y \to B$ be morphisms of `TopCat.{u}`. Their [homotopy pullback](homotopy-pullback.md) $X \times^h_B Y$ is the pullback in `TopCat` of $f \times g \colon X \times Y \to B \times B$ along the [endpoint map](path-endpoints.md) $PB \to B \times B$, where $PB$ is the compact-open [path object](path-object.md) of $B$. Thus a point is a triple $(x, y, \gamma)$ with $\gamma$ a path in $B$ from $f(x)$ at time $0$ to $g(y)$ at time $1$. The path of a point ends at the image of its right coordinate: as morphisms $X \times^h_B Y \to B$, the [path projection](homotopy-pullback-path.md) followed by [evaluation at $1$](path-eval-one.md) equals the [right projection](homotopy-pullback-right.md) followed by $g$, that is, $\gamma(1) = g(y)$.

## Sources

- [`TopCat.homotopyPullbackPath_evalOne`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Category/TopCat/HomotopyPullback.lean#L134).
