# Cut method for Wiener and Szeged indices of partial cubes and benzenoids

In a partial cube (an isometric subgraph of a hypercube) the Wiener index is the sum, over the Djoković–Winkler edge classes, of the product of the orders of the two sides of the cut; for benzenoid systems these classes are the straight elementary cuts.

Let $G=(V,E)$ be a finite connected simple graph with $n\ge1$ vertices. $G$ is a partial cube if there is a map $\iota:V\to\{0,1\}^k$ for some $k$ with $d_G(x,y)$ equal to the Hamming distance of $\iota(x),\iota(y)$ for all $x,y$. On edges define the Djoković–Winkler relation: $xy\,\Theta\,uv$ iff $d(x,u)+d(y,v)\ne d(x,v)+d(y,u)$. If $G$ is a partial cube, then $\Theta$ is an equivalence relation, and for every $\Theta$-class $F$ the graph $G-F$ has exactly two components, of orders $n_1(F)$ and $n_2(F)=n-n_1(F)$. Moreover

$$W(G)=\sum_{F\in E/\Theta}n_1(F)\,n_2(F),\qquad Sz(G)=\sum_{F\in E/\Theta}|F|\,n_1(F)\,n_2(F),$$

where $W$ is the Wiener index and $Sz$ the Szeged index. A benzenoid system is a finite union of hexagons of the regular hexagonal tiling whose interior is connected and simply connected, i.e. its boundary is a single simple cycle; every benzenoid system is a partial cube, and its $\Theta$-classes are its elementary cuts, the sets of edges crossed by a straight segment through the midpoint of an edge, orthogonal to it, extended in both directions until it first meets the boundary.

## Context

Graduate chemical graph theory. Trees are partial cubes whose $\Theta$-classes are single edges, recovering Wiener's formula. The cut method reduces the Wiener index of a benzenoid hydrocarbon to a sum over its three families of parallel cuts; it does not apply to benzenoid-like graphs with holes, which need not be partial cubes.

## Depends on

- [Wiener index of an induced subgraph](../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/wiener-connectors/minimum-wiener-connector-wiener-index.md)
- [Klavžar–Rajapakse–Gutman Szeged–Wiener theorem](szeged-wiener-index-inequality.md)

## Proof depends on

- [Wiener index of an induced subgraph](../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/wiener-connectors/minimum-wiener-connector-wiener-index.md)

## Expansion

Winkler's theorem: a connected graph is a partial cube iff it is bipartite and $\Theta$ is transitive; then each class $F$ is the set of edges between the two convex halves $W_{ab}=\{w:d(w,a)<d(w,b)\}$ and $W_{ba}$ for any $ab\in F$, and $d(x,y)$ equals the number of classes separating $x$ from $y$ (each separating class is crossed exactly once by a geodesic). Summing over pairs gives the $W$ formula. Since $G$ is bipartite, no vertex is equidistant from the ends of an edge, so for $ab\in F$ we have $n_a=|W_{ab}|$, $n_b=|W_{ba}|$, giving the $Sz$ formula. For benzenoids, prove that each elementary cut disconnects the system into two parts (simple connectedness) and that the cut edges are pairwise $\Theta$-related and that edges of distinct cuts are not, so the cuts are the $\Theta$-classes. Lean ingredients: the relation $\Theta$, Winkler's characterization of partial cubes, convexity of halves, and a combinatorial model of the hexagonal lattice and its elementary cuts.

## Sources

- Sandi Klavžar, Ivan Gutman and Bojan Mohar, *Labeling of Benzenoid Systems which Reflects the Vertex-Distance Relations*, Journal of Chemical Information and Computer Sciences 35(3) (1995) 590–593. <https://doi.org/10.1021/ci00025a030>
- S. Klavžar, A. Rajapakse and I. Gutman, *The Szeged and the Wiener index of graphs*, Applied Mathematics Letters 9(5) (1996) 45–49. <https://doi.org/10.1016/0893-9659(96)00071-7>
