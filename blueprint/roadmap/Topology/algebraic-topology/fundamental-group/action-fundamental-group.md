# Action Fundamental Group

Let a group $G$ act on a topological space $X$ so that each map $y \mapsto g \cdot y$ is continuous, and let $x \in X$. The
**fundamental group of the action** of $G$ on $X$ at $x$ is the set of pairs $(g, [\alpha])$ of an element $g \in G$ and a
homotopy class, relative to the endpoints, of paths $\alpha$ in $X$ from $x$ to $g \cdot x$. Its group structure is
$(g, [\alpha]) (h, [\beta]) = (gh, [\alpha \cdot g\beta])$, where $g\beta$ is the translate of $\beta$, a path from $g \cdot x$ to
$(gh) \cdot x$, and $\alpha \cdot g\beta$ runs through $\alpha$ first; the identity is $(1, [\text{constant path at } x])$ and the
inverse of $(g, [\alpha])$ is $(g^{-1}, [g^{-1}\alpha^{-1}])$. No topology on $G$ or proper-discontinuity assumption on its action is needed.

## Sources

- [`MathlibExt.ActionFundamentalGroup`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/FundamentalGroupoid/ActionFundamentalGroup.lean#L71).
