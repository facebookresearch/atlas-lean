# Ends of locally compact spaces

Remove a compact set from the real line and look at the components that still run to infinity. Removing a larger compact set refines what you see. An **end** is a choice of one such component after *every* compact set has been removed, consistent under these refinements.

Let $X$ be a Hausdorff space in which every point has a compact neighbourhood. For each compact $K\subseteq X$, give the following set the discrete topology:

$$
D_K=\{C:C\text{ is a connected component of }X\setminus K
                 \text{ and }\overline C^{\,X}\text{ is not compact}\}.
$$

The closure is taken in $X$, not in $X\setminus K$. For example, deleting $1$ from the ray $[0,\infty)$ leaves two components. The component $[0,1)$ is noncompact in its own right, but its closure in the ray is compact; only $(1,\infty)$ belongs to $D_{\{1\}}$.

If $K\subseteq L$, a component in $D_L$ lies in a unique component of $X\setminus K$. This larger component also has noncompact closure: otherwise its compact closure would contain the smaller closure as a closed subset. This gives a map $p_{KL}:D_L\to D_K$. The **space of ends** is the inverse limit

$$
\operatorname{Ends}(X)=
\left\{(C_K)_K\in\prod_K D_K : p_{KL}(C_L)=C_K\text{ whenever }K\subseteq L\right\}
$$

with the subspace topology of the product. One gets the same limit and topology by starting with all complementary components: a compatible family cannot choose a component $C$ with compact ambient closure at $K$, since the larger compact cut $K\cup\overline C^{\,X}$ leaves no component inside $C$. The coordinate neighbourhoods are therefore the same. Fixing one coordinate gives a set that is both open and closed. These sets form a basis: to refine finitely many coordinate conditions around an end, fix its coordinate at the union of the corresponding compact sets. Distinct ends differ at some coordinate, so these sets separate them; in particular the end space is totally disconnected. If $X$ is compact, taking $K=X$ leaves no component, and there are no ends.

**Why there are only finitely many choices at each stage.**

**Theorem.** If $X$ is also path-connected and locally connected, then $D_K$ is finite for every compact $K\subseteq X$, and $\operatorname{Ends}(X)$ is compact. No countability hypothesis is needed.

For nonempty $K$, take a compact neighbourhood $W$ of $K$: finitely many interiors of compact neighbourhoods cover $K$, and the union of those finitely many compact sets does the job. Thus $K\subseteq\operatorname{int}W$. The frontier $\partial W$ is closed in the compact space $W$, hence compact, and it is disjoint from $K$.

Every $C\in D_K$ meets that frontier. Indeed $C$ contains a point outside $W$, since $W$ is closed and compact. Join this point by a path to a point of $K$. The first time the path meets $W$ exists because $W$ is closed; the meeting point is on $\partial W$. The path up to and including this point avoids $K$, so the point is still in $C$.

The components of the open set $X\setminus K$ are open by local connectedness. They therefore give an open cover of $\partial W$. Choose a finite subcover. Any component meeting the frontier must be one of its members, since distinct components are disjoint. This proves finiteness; for $K=\varnothing$, path connectedness gives at most one component to begin with. The stages are now finite discrete spaces, hence compact Hausdorff. Their inverse limit is closed in their compact product: each compatibility equation is a closed condition. This proves compactness of the end space, not finiteness of the set of ends.

**When a sequence of compact sets suffices.**

Suppose $X$ has a **compact exhaustion**: compact sets $K_n$, indexed by $n\geq 0$, with $K_n\subseteq\operatorname{int}K_{n+1}$ and $\bigcup_n K_n=X$. The interiors then cover $X$, so each compact $K$ is contained in some $K_n$. An arbitrary countable compact cover need not itself be cofinal in this way. For a locally compact Hausdorff space, however, σ-compactness guarantees that a compact exhaustion can be chosen.

Restriction to the $K_n$ identifies the end space homeomorphically with the sequences $C_n\in D_{K_n}$ satisfying $C_{n+1}\subseteq C_n$. To recover the coordinate at any compact $K$, choose $n$ with $K\subseteq K_n$ and take $p_{K,K_n}(C_n)$. Choosing a later stage gives the same answer by compatibility. This inverse is continuous because each recovered coordinate depends on one discrete coordinate; restriction is continuous by projection. Agreement at stage $n$ fixes the entire earlier prefix. These prefix neighbourhoods give a compatible metric: give distinct ends distance $2^{-m}$, where $m$ is their first differing stage, and an end distance zero from itself. This metrizability uses the exhaustion, **not** the finiteness theorem. With both sets of hypotheses, the end space is compact, metrizable and totally disconnected.

For example, the exhaustion of $\mathbb R$ by $[-n,n]$ gives two coherent tails, hence two discrete ends. In $\mathbb R^d$ for $d\geq2$, the exterior of each closed ball is connected and unbounded, giving one end. For a use of the same construction in surface classification, see [Which ends carry genus?](../manifolds-geometric-topology/classification-of-surfaces/which-ends-carry-genus.md).

**Which spaces occur as end spaces?**

**Realisation.** Every compact totally disconnected metric space $Z$ is homeomorphic to the end space of a locally finite tree with unit-length edges. This gives the compactly exhausted Hausdorff witness asked for in Paulin’s E.53. For nonempty $Z$, the standard model identifies $Z$ with a closed subset of Cantor space and takes the subtree of the rooted binary tree traced out by its rays. No perfectness assumption is needed.

**Proof by a partition tree.** Here is a direct construction in the given metric on $Z$; its vertices may have more than two children. We construct a witness $X$ from unit-length edges. Take the whole tree, edges as well as vertices, with its path metric. If $Z$ is empty, a one-vertex tree suffices. Otherwise start with the partition $\mathcal P_0=\{Z\}$. Choose successive finite partitions $\mathcal P_n$ into nonempty clopen sets, each refining the last, with all diameters at most $2^{-n}$ for $n\geq 1$. Indeed, a compact totally disconnected metric space has a clopen basis. Inside each old part cover by clopen sets of the desired diameter, take a finite subcover, then subtract the preceding sets from each member and discard empty differences.

To see why clopen sets form a basis here, fix $x\in Z$ and let $Q$ be the intersection of all its clopen neighbourhoods. Whenever an open set $O$ contains $Q$, the complements of those neighbourhoods cover the compact set $Z\setminus O$. Finitely many suffice. Intersecting the corresponding neighbourhoods gives a clopen $W$ with $Q\subseteq W\subseteq O$ (take $W=Z$ for the empty intersection).

If $Q$ were disconnected, it would split into two disjoint nonempty relatively closed sets $A,B$, with $x\in A$. They are closed in $Z$ since $Q$ is closed. They have disjoint open neighbourhoods $U,V$: take the points nearer to $A$ than to $B$, and the points nearer to $B$ than to $A$, respectively. These sets are open because distance to a nonempty set is $1$-Lipschitz. Apply the preceding argument to $O=U\cup V$. Now $W\cap U$ is clopen in $Z$: it is open, and its complement is $(Z\setminus W)\cup(W\cap V)$, also open. It contains $x$ but misses $B$, contradicting the definition of $Q$. Thus $Q$ is connected, so total disconnectedness gives $Q=\{x\}$. Applying the same finite-cover argument to any open neighbourhood of $x$ gives the required clopen neighbourhood inside it.

Make a vertex $(n,A)$ for each $A\in\mathcal P_n$. Join each vertex at level $n+1$ by one edge to its unique parent at level $n$. Keep the level labels even when a part does not split. The resulting tree is locally finite, path-connected and locally path-connected. The closed balls $H_n$ about its root of radii $n+\tfrac12$ are compact: each consists of finitely many closed edges and edge segments. They satisfy $H_n\subseteq\operatorname{int}H_{n+1}$ and exhaust the tree; every compact subset lies in one because its distance from the root is bounded. Cutting at these half-integer radii leaves one component for each part at level $n+1$: its incoming half-edge, with the cut point removed, leads to the entire descendant tree. Each such component is unbounded, since a point of the part determines descendants at every later level. Its closure is therefore noncompact. Passing to the preceding cut sends a part to its parent.

An end now selects a nested chain of nonempty clopen parts. Compactness gives a point in their intersection; the diameter bound makes it unique. Conversely each point selects its containing part at every level. This is a homeomorphism, not just a bijection: an end cylinder corresponds exactly to its clopen part, and the shrinking parts form a neighbourhood basis in $Z$. For a singleton the tree is an infinite ray, not a single vertex.

**The binary tree (Paulin, E.52).** For $Z=\{0,1\}^{\mathbb N}$, take the partitions by word prefixes. In this binary tree a word $u$ is joined to each of $u0$ and $u1$. The path from $u$ to $v$ goes back to their longest common prefix $u\wedge v$ and then down to $v$, so its length is $|u|+|v|-2|u\wedge v|$. Infinite words give the ends with their usual Cantor topology.

## Expansion

- Construct the compact-indexed system of surviving components and identify its clopen coordinate neighbourhoods.
- Separate the finite-stage theorem from its compactness consequence: show that every surviving component meets the compact frontier, then apply compactness of an inverse limit of finite discrete spaces.
- Compare the full system with a cofinal compact exhaustion by giving the continuous inverse to restriction.
- Realise the prescribed compact totally disconnected metric space as the ends of a locally finite unit-edge tree. Establish the clopen-basis step before refining the partitions, and identify component cylinders with their clopen parts. This also supplies the Hausdorff witness with compact exhaustion in E.53.

## Depends on

- [Hausdorff space](../general-topology/hausdorff-separation/hausdorff-space.md)
- [Compact space](../topological-spaces/compact-space.md)
- [Inverse limit as compatible tuples](../general-topology/inverse-limits-of-topological-spaces/carrier.md)
- [Product topology](../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Closure of a subset](../topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Subspace topology](../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Homeomorphism](../topological-spaces/homeomorphism.md)

## Proof depends on

- [A closed subset of a compact space is compact](closed-subset-compact.md)
- [The inverse limit of compact Hausdorff spaces is compact](../general-topology/inverse-limits-of-topological-spaces/is-compact-carrier.md)
- [The distance to a set is 1-Lipschitz](../metric-spaces/distance-to-a-set.md)
- [Interior of a subset](../topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Boundary of a subset](../topological-spaces/open-and-closed-sets/boundary-of-subset.md)

## Sources

- The [Mathlib clopen-basis instance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Separation/Regular.lean#L906-L915), `instZeroDimensionalSpaceOfT2SpaceOfTotallyDisconnectedSpaceOfWeaklyLocallyCompactSpace`, applies to every weakly locally compact Hausdorff totally disconnected space, in particular to the compact metric space used in the tree construction. At the same revision [`TopologicalSpace.IsOpenCover.exists_finite_nonempty_disjoint_clopen_cover`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Separation/DisjointCover.lean#L55-L63) gives the finite disjoint refinement obtained above by taking differences.

- Frédéric Paulin, *Topologie, analyse et calcul différentiel*, ENS, preliminary 2008–09 edition, [§4.5, pp.132–135](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=132): the all-compacta definition, Proposition 4.24, the exhaustion description and the Euclidean examples. The finite frontier cover above proves the stated proposition directly without extracting a subsequence. The ray example and first-differing-stage metric are direct deductions from the definitions.
- Frédéric Paulin, [§4.5, E.52–53, pp.135–136](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=136), asks for the end space of the binary tree in E.52 and, in E.53, for some Hausdorff space with a compact exhaustion realising the given end space. E.53 does not prescribe a tree. The partition tree above supplies such a witness.
- G. Domat, H. Hoganson and S. Kwak, [*Generating sets and algebraic properties of pure mapping class groups of infinite graphs*](https://doi.org/10.5802/ahl.238), *Annales Henri Lebesgue* 8 (2025), 373–416. [§3.4, p. 394, paragraph before Theorem 3.17](https://ahl.centre-mersenne.org/item/10.5802/ahl.238.pdf#page=22) identifies compact totally disconnected metrizable spaces with closed subsets of Cantor space and takes the subtree of the rooted binary tree with the prescribed end space. [§2.1, pp. 380–381](https://ahl.centre-mersenne.org/item/10.5802/ahl.238.pdf#page=8) uses the topological graph and complementary components over all compact cuts; [Definition 2.8, p. 383](https://ahl.centre-mersenne.org/item/10.5802/ahl.238.pdf#page=11) gives the unit-edge path metric on standard graphs, including trees with no attached loops. The empty case needs only a single vertex.
- Bruce Hughes, [*Trees and ultrametric spaces: a categorical equivalence*](https://doi.org/10.1016/j.aim.2003.11.008), *Advances in Mathematics* 189 (2004): [§6, Theorem 6.3 and Proposition 6.4](https://math.vanderbilt.edu/hughescb/Publications/2004_Trees.pdf#page=22) realize a complete bounded ultrametric space, up to similarity, as the rooted ray space of a metric tree; [§9, Definition 9.1](https://math.vanderbilt.edu/hughescb/Publications/2004_Trees.pdf#page=36) gives the binary tree and its end cylinders. Here the half-integer cuts verify the identification with the topological end space defined above.
- Same edition of Paulin, [§2.4, pp.59–61, especially Proposition 2.10](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=60), for the topology and closedness of the inverse limit; [§4.5, E.50 and its solution sketch, p.137](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=137), for compact neighbourhoods of a compact set.
