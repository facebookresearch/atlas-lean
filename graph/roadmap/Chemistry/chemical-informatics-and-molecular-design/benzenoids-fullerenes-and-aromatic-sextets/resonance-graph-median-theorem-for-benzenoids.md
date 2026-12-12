# Zhang–Lam–Shiu resonance graph connectedness and median theorem

The resonance graph of a Kekuléan benzenoid, whose vertices are Kekulé structures joined when they differ on a single hexagon, is connected and is a median graph; in particular it embeds isometrically in a hypercube.

Use benzenoid systems $B$, hexagons and Kekulé structures as in the [John–Sachs determinant theorem](john-sachs-determinant-theorem-for-benzenoids.md), and assume $K(B)\ge1$. The *resonance graph* (or $Z$-transformation graph) $R(B)$ is the simple graph whose vertices are the Kekulé structures of $B$, with $M_1M_2$ an edge exactly when the symmetric difference $M_1\triangle M_2$ is the edge set of one hexagon of $B$. For vertices $a,b$ of a connected graph let $I(a,b)$ be the set of vertices on shortest $a$–$b$ paths. A connected graph is *median* if for any three vertices $a,b,c$ the set $I(a,b)\cap I(b,c)\cap I(c,a)$ has exactly one element.

**Theorem.** For every benzenoid system $B$ with $K(B)\ge1$:

1. $R(B)$ is connected.
2. $R(B)$ is a median graph.
3. Consequently $R(B)$ is bipartite and admits an isometric embedding into a hypercube $Q_d$ (a binary coding of the Kekulé structures in which graph distance is Hamming distance); the least such $d$ is the number of $\Theta$-classes (Djoković–Winkler classes) of edges of $R(B)$.

When $K(B)=1$, $R(B)$ is a single vertex and the statements are trivial.

## Context

Research-level mathematical chemistry. Resonance graphs encode which Kekulé structures interconvert by rotating the double bonds of one aromatic sextet; connectedness was proved by Zhang, Guo and Chen, and Zhang, Lam and Shiu established the median property with an explicit binary coding of the Kekulé structures of benzenoid systems.

## Depends on

- [John–Sachs determinant theorem for Kekulé counts of benzenoids](john-sachs-determinant-theorem-for-benzenoids.md)

## Proof depends on

None.

## Expansion

Colour $B$ properly; call an $M$-alternating hexagon *proper* if its clockwise edges from black to white lie in $M$. Twisting a proper hexagon into an improper one orients the edges of $R(B)$; for plane bipartite graphs with a perfect matching this orientation is the Hasse diagram of a finite distributive lattice on the Kekulé structures of each normal component (Lam–Zhang), and for a benzenoid the fixed edges split $B$ into normal components with $R(B)$ the Cartesian product of their resonance graphs. Hasse diagrams of finite distributive lattices are connected and median (via Birkhoff's representation as order ideals of a poset, where the median of three ideals is $(I\cap J)\cup(J\cap K)\cup(K\cap I)$), and Cartesian products preserve both properties. The binary coding of Zhang, Lam and Shiu records, for each Kekulé structure, which side of a fixed family of cuts each hexagon's double bonds lie on, and realizes the isometric embedding directly. Missing prerequisites on the graph: resonance graphs, median graphs and the $\Theta$ relation, the distributive lattice of perfect matchings of plane bipartite graphs, Birkhoff's representation theorem, and medians in Cartesian products.

## Sources

- Heping Zhang, Peter Che Bor Lam and Wai Chee Shiu, *Resonance Graphs and a Binary Coding for the 1-Factors of Benzenoid Systems*, SIAM Journal on Discrete Mathematics 22 (2008), no. 3, 971–984. <https://doi.org/10.1137/070699287>
