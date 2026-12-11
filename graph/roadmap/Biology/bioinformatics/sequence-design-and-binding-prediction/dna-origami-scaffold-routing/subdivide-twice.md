# Twice-subdivided multigraph

The twice-subdivided multigraph $G_2$ of an edge-indexed
multigraph $G$ has as vertices the vertices of $G$ and one new vertex for each half-edge of $G$. Its
edges are, for each half-edge $(v, e)$, an edge $e_v$ joining $v$ to the new vertex of $(v, e)$,
and, for each edge $e$ of $G$ with endpoints $u$ and $v$, an edge $e_c$ joining the new vertices of
$(u, e)$ and $(v, e)$. Thus every edge of $G$ is replaced by a path of three edges.

## Sources

- J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), proof of Theorem 2 (Section 4).
