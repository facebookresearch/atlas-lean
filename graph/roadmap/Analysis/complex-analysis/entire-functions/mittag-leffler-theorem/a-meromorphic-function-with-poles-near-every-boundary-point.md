# A meromorphic function with poles near every boundary point

For each open set $U\subseteq\mathbb C$ there is a meromorphic function on $U$ such that every disc centered at any $p\in\partial U$ contains infinitely many distinct poles in $U$. The boundary here is taken in the plane. If it is empty, the zero function suffices.

## Depends on

- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): since $U$ is open, a boundary point lies outside $U$ but every neighborhood of it meets $U$.
- [Meromorphic functions in the unit disc](../../geometric-function-theory/collingwood-s-problem-on-asymptotic-values/is-meromorphic-in-disc.md): meromorphy is local, so the disc description applies in a neighborhood of each point of $U$. The function takes the sphere value $\infty$ at a pole.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md) and [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): at stage $n\ge1$, cover $\partial U\cap\{|z|\le n\}$ by finitely many discs of radius $1/n$ centered on that compact set. In each disc choose a point of $U$ different from all earlier choices. This is possible because its intersection with $U$ is nonempty and open. For fixed $p\in\partial U$, every stage with $n\ge |p|$ supplies a new point within $2/n$ of $p$. Conversely each stage is finite and all its chosen points are within $1/n$ of the boundary. Thus every compact subset of $U$, being a positive distance from the boundary, meets only finitely many chosen points.
- [A dominated series of holomorphic functions is holomorphic](../../cauchy-theory/holomorphic-sum-of-dominated-series.md): enumerate the chosen points as $a_1,a_2,\ldots$ and set $f(z)=\sum_{j\ge1}2^{-j}/(z-a_j)$ off that set. At $q\in U$, local finiteness gives $r>0$ such that the disc of radius $2r$ about $q$ is in $U$ and contains no chosen point other than possibly $q$. On the disc of radius $r$, omitting the term centered at $q$ if present, the terms are bounded by $2^{-j}/r$. The remaining series is holomorphic there.
- [Principal part with finitely many coefficients](principal-part.md): at each $a_j$ the term omitted from that local holomorphic sum is $2^{-j}/(z-a_j)$, so $a_j$ is a genuine simple pole. Away from the chosen points nothing was omitted, hence there are no other poles.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=219), v1.10 (November 5, 2026), §9.4. The existence of a meromorphic function with infinitely many poles near each boundary point is posed as an exercise in Exercise 9.4.4, printed p. 219. Its hint calls for constructing the pole set; the finite covers and the series with summable residues above verify the exercise.
