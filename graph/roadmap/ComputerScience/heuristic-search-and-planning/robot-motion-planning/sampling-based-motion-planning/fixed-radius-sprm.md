# Fixed-radius simplified probabilistic roadmap

Let $F$ be the free space of a Euclidean path-planning problem, with positive
finite volume, and let $s\in F$ be its initial configuration. Fix a connection
radius $r>0$. Draw $n$ independent points $Y_1,\ldots,Y_n$ uniformly from $F$
with respect to volume. The simplified probabilistic roadmap (sPRM) has vertex set

$$
V_n=\{s\}\cup\{Y_1,\ldots,Y_n\}.
$$

For distinct $u,v\in V_n$, it includes both directed edges $(u,v)$ and $(v,u)$
exactly when $\lVert u-v\rVert_2\le r$ and the entire straight segment $[u,v]$
lies in $F$. This test applies even when the vertices already belong to the same
connected component. The start is included without being sampled; no goal point
is inserted.

## Depends on

- [Uniform probability law on the free space](../../../not-yet-classified/robust-feasibility/free-law.md)

## Proof depends on

None.

## Sources

- S. Karaman and E. Frazzoli, [*Sampling-based algorithms for optimal motion planning*](https://doi.org/10.1177/0278364911406761), *International Journal of Robotics Research* 30(7) (2011), 846–894. [arXiv:1105.1186v1](https://arxiv.org/pdf/1105.1186v1), Appendix A (closed-ball notation), §3.1 (sampling, near vertices and collision test), §3.2, Algorithm 2.
