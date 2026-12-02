# Reading a fundamental group from edges and attaching loops

For a connected CW complex with a base vertex, the edges outside a spanning tree of its $1$-skeleton give generators of its fundamental group; the attaching loops of its $2$-cells give all the defining relations.

Take two vertices $v,w$ joined by three edges $t,p,q$, all oriented from $v$ to $w$. Use $t$ as the route back to base: the loops $a=p\bar t$ and $b=q\bar t$ freely generate the fundamental group at $v$. Now glue a disk around the route $p\bar q$. Its boundary reads $ab^{-1}$, so the disk identifies $a$ with $b$ and the resulting group is infinite cyclic. This calculation uses one edge to connect the vertices, the other edges to make generators, and the disk to impose a relation. Here and below paths in a word are traversed from left to right; a bar means the reverse path.

## Which edges give generators?

Let $G$ be a nonempty connected graph, meaning a one-dimensional CW complex (a single vertex is allowed). Edges may be loops and different edges may have the same endpoints. Choose a base vertex $v$ and a **spanning tree** $T$: a connected subgraph containing every vertex and no cycle. One can build it by starting at $v$ and, for every vertex at edge distance $n+1$, choosing just one edge back to distance $n$. This works for infinite graphs, too: in a connected CW graph every vertex is reachable by a finite edge path, since each set of reachable vertices together with its edges is both open and closed.

Write $P_u$ for the simple tree path from $v$ to a vertex $u$. Choose one orientation for each edge outside $T$. An oriented edge $e:u\to z$ gives the based loop

$$g_e=P_u\,e\,\overline{P_z}.$$

These loops are a **free basis** of $\pi_1(G,v)$. To see why, contract the tree to $v$ along its unique paths to the root. This contraction is continuous even for an infinite tree: on each closed edge it moves through just a finite path, and the weak topology tests continuity cell by cell, also after product with the time interval. Since $T$ is a contractible CW subcomplex, the quotient map $G\to G/T$ is a homotopy equivalence by homotopy extension (Hatcher, Proposition 0.17); it induces an isomorphism at the marked vertex. The quotient has one vertex and one circle per edge outside $T$; $g_e$ becomes one traversal of that circle. A finite bouquet has the free group on its circles by the open-cover theorem of van Kampen (Hatcher, Theorem 1.20 and Example 1.21; start with $\pi_1(S^1)=\mathbb Z$ and add one circle at a time). For an arbitrary bouquet with the CW topology, each loop and each homotopy between loops has compact image in a finite subcomplex (Hatcher, Proposition A.1). Thus every word is finite and no extra relation appears at an infinite stage. For a finite connected graph the rank is $|E|-|V|+1$, since the tree uses $|V|-1$ edges; for an infinite graph use the set of edges outside $T$ itself.

In an edge path, record $g_e$ when crossing $e$ forwards, $g_e^{-1}$ when crossing backwards, and nothing when crossing a tree edge. The inserted tree paths at consecutive vertices cancel in pairs. Reversing a chosen edge orientation merely inverts the corresponding generator.

## Which loops give relations?

Now let $X$ be a connected CW complex with base vertex $v$. Its $1$-skeleton $G=X^{(1)}$ is connected: edges connect vertices, while each higher-dimensional disk attaches along a connected sphere and cannot join different components. Choose a spanning tree of $G$ as above. For each $2$-cell $D_\alpha$ choose an oriented boundary loop $f_\alpha:S^1\to G$ given by its attaching map. Join $v$ to $f_\alpha(1)$ by a path $c_\alpha$ in $G$. Let $w_\alpha$ be the word for the based class of $c_\alpha f_\alpha\bar c_\alpha$ in the free basis. The attaching map need not embed its boundary, hit a vertex at $1$, or literally run along a finite list of edges. It is the **homotopy class** of the whiskered loop that has a finite edge-word representative. Changing the joining path conjugates the word; reversing the boundary orientation inverts it.

The inclusion of the graph induces the presentation

$$\pi_1(X,v)\ \cong\ \langle\,g_e\ (e\notin T)\mid w_\alpha=1\ (D_\alpha\text{ a }2\text{-cell})\,\rangle.$$

The relators generate the kernel as a **normal** subgroup: one can go out from the basepoint, go around the boundary of a disk, and return along the reverse route. Why are there no other relations? For a single disk of dimension $n\ge2$, cover the new space by an open ball inside the disk and the complement of a smaller concentric closed ball. The second open set retracts onto the old space by sliding its collar outwards. The overlap is an annulus of homotopy type $S^{n-1}$; take a basepoint there and transport along a radius and a joining path. For $n=2$, van Kampen kills precisely the normal closure of the image of the annulus generator, the attaching word. For $n\ge3$ the overlap is simply connected since $\pi_1(S^{n-1})=0$ (Hatcher, Proposition 1.14), so inclusion leaves the group unchanged. For arbitrarily many cells the same conclusion follows from the compact images of loops **and of homotopies**: at a single layer keep the whole old skeleton and adjoin finite sets of new cells. Any representative and any witness of equality lie in a finite subcomplex, so use at most finitely many cells of that layer. Across all layers those compact images also have bounded dimension. This passes the calculation to the union without assuming that maps from the finite stages are injective.

Thus $X^{(1)}\hookrightarrow X$ is surjective on $\pi_1$, and $X^{(2)}\hookrightarrow X$ is an isomorphism on $\pi_1$. Every based loop can be moved into the graph while keeping its basepoint fixed; two graph loops equal in $X$ can be homotoped to one another in the $2$-skeleton, not necessarily in the graph. These are statements about loops and their homotopies, **not** deformation retractions onto the skeleta: filling a circle gives a disk, and attaching a $3$-cell to a point gives $S^3$.

## Expansion

The proof uses the based open-cover form of van Kampen for pieces and overlap path connected at their common basepoint, and the fact that every compact subset of a CW complex lies in a finite subcomplex. These are separate inputs: the first determines the kernel at an attachment, the second lets that calculation apply to infinitely many attachments. The simple connectivity of spheres of dimension at least two and the collapse of a contractible subcomplex by homotopy extension are used in the indicated steps.

## Depends on

- [CW complexes](../cw-complex.md)
- [The fundamental groupoid](../fundamental-groupoid.md)
- [Free group](../../../../GroupTheory/free-groups/free-group.md)
- [Presented group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)

## Proof depends on

- [A CW subcomplex is a cofibration](../cw-pair-cofibration.md)
- [The fundamental group of the circle](../homotopy-groups-of-spheres/pi1-circle-mul-equiv-int.md)
- [Homotopy equivalence induces an isomorphism of based fundamental groups](../../../not-yet-classified/fundamental-group-iso/mul-equiv-of-homotopy-equiv-at.md)
- [A quotient map times the identity on a locally compact space](../../../not-yet-classified/quotient-product/prod-map-left.md)

## Sources

- Frédéric Paulin, [*Topologie algébrique élémentaire*, §4.4](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=83), ENS 2009–2010, Propositions 4.10–4.11 and Corollary 4.12 (pp. 83–84); Proposition 4.13 and Corollary 4.14 (pp. 84–85); Exercises E.43–44 (p. 85, posed); Propositions 4.15–4.16 and Lemma 4.17 (pp. 85–87).
- Allen Hatcher, *Algebraic Topology*, [§1.A, Propositions 1A.1–1A.2, pp. 84–85](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=93) (the tree and its based generators); [§1.2, Proposition 1.26, pp. 49–51](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=59) (the attaching-loop kernel and the two-skeleton); [Appendix, Proposition A.1, p. 520](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=529) (compact subsets lie in finite subcomplexes).
- Allen Hatcher, *Algebraic Topology*, [Propositions 0.16–0.17, pp. 15–16](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=24) (homotopy extension and collapse); [Proposition 1.14, pp. 34–35](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=43) (simple connectivity of spheres); [Theorem 1.20 and Example 1.21, p. 43](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=52) (van Kampen and the bouquet).
