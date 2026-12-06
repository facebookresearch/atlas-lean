# Holonomy surjective

If $X$ is path-connected, the holonomy $(g, [\alpha]) \mapsto g$ of the fundamental group of the action of $G$ on $X$ at $x$ is
surjective onto $G$: for each $g \in G$ a path from $x$ to $g \cdot x$ gives an element with holonomy $g$.

Here $G$ is a group acting on a topological space $X$ so that each map $y \mapsto g \cdot y$ is continuous; no topology on $G$ and no condition such as proper discontinuity is assumed. The fundamental group of the action at a base point $x$ consists of the pairs $(g, [\alpha])$ of $g \in G$ and a homotopy class, relative to the endpoints, of paths $\alpha$ from $x$ to $g \cdot x$, with product $(g, [\alpha]) (h, [\beta]) = (gh, [\alpha \cdot g\beta])$, where $\alpha \cdot g\beta$ runs through $\alpha$ first.

## Sources

- [`MathlibExt.ActionFundamentalGroup.holonomy_surjective`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/FundamentalGroupoid/ActionFundamentalGroup.lean#L312).
