# Constant-distortion L¹ embedding of planar graph metrics

The target is a single constant $C\ge 1$ for all finite connected simple graphs on $V=\{0,\ldots,n-1\}$ with the following data. Vertices have distinct points in the plane. Each oriented adjacency $u\sim v$ has an injective continuous arc $\gamma_{uv}:[0,1]\to\mathbb R^2$ with the points of $u$ and $v$ as its values at $0$ and $1$, respectively. Arc interiors avoid all vertex points, and interiors belonging to distinct unordered edges are disjoint. The real length function $\ell$ on vertex pairs is symmetric and positive on edges. Write $d_\ell(u,v)$ for the infimum of the sums of edge lengths over walks from $u$ to $v$. The desired conclusion is a measure space $(\Omega,\mu)$ and a map $f:V\to L^1(\Omega,\mu;\mathbb R)$ such that, for every $u,v$,

$$
d_\ell(u,v)\le \lVert f(u)-f(v)\rVert_1\le C\,d_\ell(u,v).
$$

## Depends on

- A plane drawing by arcs, and the shortest-walk distance for positive symmetric edge lengths.
- Real $L^1$ distance: the integral of the absolute difference of representatives.

## From the drawing data to a finite metric

For each unordered edge $\{u,v\}$ with $u<v$, keep the supplied arc from $u$ to $v$ and discard the other. The selected arc is simple and has precisely its two vertex points as endpoints. Its interior misses every vertex, including the endpoints. Interiors of different selected arcs are disjoint, so two edges meet only at a common endpoint, and do meet there if incident. This is a drawing of the undirected graph. No agreement between opposite arcs is needed; the assigned length need not be the geometric length of either arc.

If a walk repeats a vertex, delete the segment from one occurrence to the next. The endpoints of the walk are unchanged and its length decreases by the positive sum on the deleted segment. Iterating leaves a simple path, possibly the zero-edge path from a vertex to itself. Connectedness gives a walk for each pair, and there are only finitely many simple paths between fixed endpoints. Their minimum length is therefore attained. It equals the walk infimum: each such path is a walk, and every walk shortens to such a path or is one already.

Thus $d_\ell(u,u)=0$, and for distinct vertices the minimum is positive because every candidate contains an edge. Reversing a walk preserves its length by symmetry; concatenating minimizing paths gives a walk and hence the triangle inequality. No off-edge value enters a walk sum: those values, including diagonal ones, are arbitrary subject to the stated symmetry. On a singleton only the zero distance occurs; if $V$ is empty there are no pairs to check.

## Proof depends on

- A **global cut bound**: for each such weighted planar metric there must be nonnegative cut weights and numbers $0<a\le b$ satisfying the comparisons below for **all pairs at once**, with $b/a\le C$ for one universal $C$. The weights and scale may depend on the graph and its lengths; $C$ may not depend on either, in particular not on the ratio of edge lengths.

## Expansion

For $S\subseteq V$ let $c_S(u,v)=|\mathbf 1_S(u)-\mathbf 1_S(v)|$. Given nonnegative weights $\lambda_S$, put $\delta(u,v)=\sum_S\lambda_S c_S(u,v)$. On the finite set of cuts with counting measure, take the coordinate $F(v)_S=\lambda_S\mathbf 1_S(v)$. Then

$$
\lVert F(u)-F(v)\rVert_1=\sum_S\lambda_S c_S(u,v)=\delta(u,v).
$$

The cut sum alone can vanish on distinct vertices. If $a\,d_\ell\le\delta\le b\,d_\ell$, dividing $F$ by $a$ gives the required lower factor $1$ and upper factor $b/a$. The lower bound makes this map injective on distinct vertices. The drawing and walk arguments identify the metric to which a cut bound would apply; they do not supply the weights or a uniform ratio.

### Example: two cuts on a four-cycle

Take the cycle $0,1,2,3,0$ with successive edge lengths $3,1/2,3,1/2$. Give $S=\{1,2\}$ weight $6$ and $T=\{2,3\}$ weight $1$. In the coordinate order $(S,T)$ the four images, in vertex order, are $(0,0),(6,0),(6,1),(0,1)$.

Each edge is shorter than the three-edge route around the other side. Between either pair of opposite vertices both routes have length $7/2$. The coordinate distances on the four consecutive pairs are $6,1,6,1$, and on the two opposite pairs they are both $7$. Thus $\delta=2d_\ell$ on all six unordered pairs: dividing the coordinates by $2$ realizes this particular metric exactly. The computation supplies cuts for this example only.

## Sources

- [Comparator statement: `OAI.PlanarL1.planar_graph_metrics_embed_L1`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PlanarL1.lean#L46-L48)
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/089.md)
- [Embedding reduction and prerequisite interfaces](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PlanarL1/Embedding.lean)
