# Radius-one flip-width is unbounded on finite graphs

For every $k\ge 1$ there is a finite simple graph $G$ with $\mathrm{fw}_1(G)>k$. Thus no bound on the class of all finite graphs exists even at the single radius $1$.

## Proof

Choose a graph of girth at least $5$ and chromatic number at least $k+4$ by Erdős's theorem. Repeatedly delete vertices of degree at most $k+2$. A nonempty graph $G$ remains: otherwise coloring in reverse deletion order would use at most $k+3$ colors. In $G$ every degree is at least $k+3$, and two distinct vertices have at most one common neighbor, since two common neighbors would give a $4$-cycle.

We claim that every $k$-flip of $G$ has at most $k$ vertices of degree at most $k$. Otherwise two such vertices $u,v$ lie in the same part. Outside $\{u,v\}$, flipping changes their adjacencies to each third vertex in exactly the same way: whether they disagree is unchanged. In $G$ their neighborhoods differ on at least $2(k+3)-2-2>2k$ vertices outside the pair, subtracting twice the possible common neighbor and discarding the two endpoints. In the flip their neighborhoods differ on at most $2k$ vertices, a contradiction.

The runner starts at any vertex. Whenever their current degree exceeds $k$, they have more neighbors in the previous graph than there are vertices of degree at most $k$ in the newly announced flip. They can take one edge to a vertex of degree greater than $k$ in that flip and continue. The runner thus avoids capture at radius one against every width-$k$ strategy.

## Depends on

- [Flip-width](../flip-width.md)

## Proof depends on

- [Erdős's theorem on graphs of high girth and high chromatic number](../../../graph-coloring/part-01/erdos-high-girth-chromatic.md)

## Sources

- S. Toruńczyk, “Flip-width: Cops and Robber on dense graphs,” FOCS 2023. Full version, arXiv:2302.00352v3, Section 5.4, Lemma 5.20 and Corollaries 5.22–5.23 (the radius-one obstruction and unboundedness).
