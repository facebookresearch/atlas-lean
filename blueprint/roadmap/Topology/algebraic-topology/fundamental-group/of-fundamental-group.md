# Of Fundamental Group

The inclusion of the fundamental group: the group homomorphism from $\pi_1(X, x)$ to the fundamental group of the action of $G$ on
$X$ at $x$ that sends a loop class $a$ at $x$ to $(1, [a^{-1}])$, where $[a^{-1}]$ is read as a class of paths from $x$ to
$1 \cdot x = x$. The inverse is there because the product $ab$ on $\pi_1(X, x)$, as `FundamentalGroup X x` defines it, traverses
$b$ first, while the product of the fundamental group of the action traverses its first factor first.

Here $G$ is a group acting on a topological space $X$ so that each map $y \mapsto g \cdot y$ is continuous; no topology on $G$ and no condition such as proper discontinuity is assumed. The fundamental group of the action at a base point $x$ consists of the pairs $(g, [\alpha])$ of $g \in G$ and a homotopy class, relative to the endpoints, of paths $\alpha$ from $x$ to $g \cdot x$, with product $(g, [\alpha]) (h, [\beta]) = (gh, [\alpha \cdot g\beta])$, where $\alpha \cdot g\beta$ runs through $\alpha$ first.

## Sources

- [`MathlibExt.ActionFundamentalGroup.ofFundamentalGroup`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/FundamentalGroupoid/ActionFundamentalGroup.lean#L335).
