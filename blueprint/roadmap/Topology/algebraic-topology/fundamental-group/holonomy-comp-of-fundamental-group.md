# Holonomy comp of Fundamental Group

The composite of the inclusion $a \mapsto (1, [a^{-1}])$ of $\pi_1(X, x)$ into the fundamental group of the action of $G$ on $X$
at $x$ with the holonomy $(g, [\alpha]) \mapsto g$ is the trivial homomorphism $\pi_1(X, x) \to G$. In the source group $\pi_1(X,x)$, the product $ab$ traverses $b$ first and then $a$.

Here $G$ is a group acting on a topological space $X$ so that each map $y \mapsto g \cdot y$ is continuous; no topology on $G$ and no condition such as proper discontinuity is assumed. The fundamental group of the action at a base point $x$ consists of the pairs $(g, [\alpha])$ of $g \in G$ and a homotopy class, relative to the endpoints, of paths $\alpha$ from $x$ to $g \cdot x$, with product $(g, [\alpha]) (h, [\beta]) = (gh, [\alpha \cdot g\beta])$, where $\alpha \cdot g\beta$ runs through $\alpha$ first.

## Sources

- [`MathlibExt.ActionFundamentalGroup.holonomy_comp_ofFundamentalGroup`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/FundamentalGroupoid/ActionFundamentalGroup.lean#L362).
