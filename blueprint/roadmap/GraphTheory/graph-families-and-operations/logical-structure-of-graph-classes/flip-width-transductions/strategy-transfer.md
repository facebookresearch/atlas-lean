# Transferring a flipper strategy along short paths

Let $G,H$ be finite simple graphs with $V(H)\subseteq V(G)$. Fix integers $k,\ell,s\ge 1$ and a radius $r\ge 1$ (also allowing $r=\infty$, with $rs=\infty$). Suppose each $k$-flip $G'$ of $G$ admits an $\ell$-flip $F(G')$ of $H$ in which every edge $uv$ satisfies $\operatorname{dist}_{G'}(u,v)\le s$. Then

$$
\mathrm{fw}_{rs}(G)\le k\quad\Longrightarrow\quad\mathrm{fw}_r(H)\le\ell.
$$

## Proof

A path of at most $r$ edges in $F(G')$ can be followed in $G'$ by concatenating paths of at most $s$ edges each. At infinite radius only connectivity matters. Also, a vertex isolated in $G'$ is isolated in $F(G')$: an edge to a distinct vertex there would give a path to it in $G'$.

Start by announcing $F(G)$ on $H$, using the unchanged graph as a $k$-flip. Unless the runner is already caught, use their position after this move as the initial position in the $G$-game. Now answer every announcement $G_i$ of the winning input strategy by announcing $F(G_i)$. The runner moves in the *previous* flip, so the path observation makes their new position a legal reply in the input game. When that position is isolated in the newly announced input flip, it is isolated in the output flip too.

## Depends on

- [Flip-width](../flip-width.md)

## Sources

- S. Toruńczyk, “Flip-width: Cops and Robber on dense graphs,” FOCS 2023. Full version, arXiv:2302.00352v3, Section 5 (the flipper game) and Section 8.2, Lemma 8.11, equation (10).
