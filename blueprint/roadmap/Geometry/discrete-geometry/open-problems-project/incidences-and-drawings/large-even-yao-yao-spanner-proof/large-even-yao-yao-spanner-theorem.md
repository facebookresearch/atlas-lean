# Yao–Yao graphs with an even cone count of at least 84 are spanners

For each integer $k\geq42$, there is a finite stretch bound $t_k$ such that, for every finite set $P$ of distinct points in the Euclidean plane, the graph $YY_{2k}(P)$ is a geometric $t_k$-spanner. In other words, every pair $u,v\in P$ is joined by a path of length at most $t_k\|u-v\|$. The bound depends on the cone count, not on the point set.

Use the same positive horizontal polar axis at every point, include the starting ray and exclude the ending ray of each sector, and break ties consistently. For outgoing ties use a fixed order of the other sites at each apex; orders for the incoming pruning can be fixed separately. Path lengths are measured in the undirected graph after pruning with Euclidean edge weights.

The bound in Li and Zhan's Theorem 2 can be chosen with

$$
t_k=\frac{\sqrt2}{1-2\sin(\pi/8)}+O(k^{-1})\quad\text{as }k\to\infty.
$$

The leading constant is approximately $6.03$. The asymptotic bound does not say that $6.03$ itself suffices for every $k\geq42$.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), using the left-closed convention.
- [Geometric spanner](../../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md).

## Proof depends on

- [Stretch bound for the trapezoidal Yao graph away from grid rays](trapezoidal-yao-spanners.md), with $2k$ in place of its sector parameter. For sites avoiding the grid rays, first take a trapezoidal Yao path of length at most $\tau_{2k}\|u-v\|$.
- [The large-even Yao–Yao graph spans trapezoidal Yao edges away from grid rays](yao-yao-spans-trapezoidal-edges.md). Replace each edge by a path in the pruned graph of length at most $\rho_k$ times its Euclidean length. Concatenation gives $t_k=\rho_k\tau_{2k}$; neither step requires the pruned graph to contain the intermediate graph.
- A sufficiently small positive rotation of the whole finite point set removes grid-ray incidences without changing either Yao pass. Keep the polar axis fixed and carry the tie orders along with the sites. For each of the finitely many ordered pairs, its angle has a positive counterclockwise distance to the next grid ray, even if it is on its starting ray. Use a positive rotation smaller than every one of those distances. All directed pairs remain in their original half-open sectors, all distances stay the same, and both edge selections are preserved. Transport the path back by the inverse rotation.
- The two asymptotic bounds for $\rho_k$ and $\tau_{2k}$ in the source give the displayed leading constant.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, LIPIcs 57, 62:1–62:13, Theorem 2 (restated on p. 62:11), §§2–4.
