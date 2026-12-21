# MDD intersection and support pruning

Intersecting two ordered MDDs and projecting the surviving arcs back to the first diagram removes exactly the arcs with no common-path support. The result is MDD consistency, not a requirement that every remaining complete path be shared by the two diagrams.

Use [ordered MDDs and MDD consistency](mdd-consistency.md). Let $M$ and $M'$ follow the same ordered variables $x_1,\ldots,x_n$. For each diagram, outgoing labels at a node are pairwise distinct. Let $|V(M)|$ be the number of nodes, $|M|$ the number of arcs, and $w(M')$ the maximum number of nodes in a layer of $M'$. The diagram $M$ is **MDD consistent with respect to $M'$** when each of its arcs lies on a root-to-terminal path whose labels also form a root-to-terminal path of $M'$.

## Intersection and pruning

Start with the pair of roots. At each layer, create a node $(v,v')$ for each reached pair of nodes of $M$ and $M'$. Add an arc with label $a$ from $(v,v')$ to $(\tilde v,\tilde v')$ precisely when the two diagrams have arcs with that label from $v$ to $\tilde v$ and from $v'$ to $\tilde v'$. Reuse a node when its pair has already been created in that layer.

Trim the intersection $I$ to its root-to-terminal paths. Mark an arc of $M$ leaving $v$ with label $a$ as supported precisely when an arc of $I$ with that label leaves some pair $(v,v')$. Delete every unmarked arc from $M$, then trim $M$ to its root-to-terminal paths. If $I$ has no such path, there is no common assignment and no arc of $M$ has support.

## Theorem

The intersection represents exactly the assignments represented in both input diagrams. The pruning algorithm keeps exactly the arcs of $M$ that lie on a root-to-terminal path whose labels also form a root-to-terminal path of $M'$. It therefore establishes MDD consistency of $M$ with respect to $M'$.

Given adjacency lists and constant-time lookup of the outgoing arc of $M'$ with a specified label at a node, the algorithm takes

$$
O\bigl(n+|V(M)|+|M|\,w(M')\bigr)
$$

time and space, including scans of the layers and the node records of $M$. Bergman, Cire and van Hoeve state $O(|M|w(M'))$.

The pruned diagram may recombine supported arcs into a complete path absent from $M'$.

## Remarks

The source's claims beyond the statement above. Bergman, Cire and van Hoeve (§4, p. 707): "Although MDD intersections are stronger than MDD consistency, their limitation is that the width of the intersection MDD may be as large as the product of the widths of $M$ and $M'$."

## Depends on

- [MDD consistency](mdd-consistency.md): diagrams, size, width, paths and arc support.

## Proof depends on

- [MDD consistency](mdd-consistency.md): pairwise distinct outgoing labels and the definition of support.

## Sources

- D. Bergman, A. A. Cire and W.-J. van Hoeve, *MDD propagation for sequence constraints*, Journal of Artificial Intelligence Research 50 (2014), 697–722, [doi:10.1613/jair.4199](https://doi.org/10.1613/jair.4199), §4, Algorithms 1–2, Theorem 2 and its proof, pp. 705–707. Read in the [publisher's PDF](https://www.jair.org/index.php/jair/article/download/10895/25983/20327). The paragraph after the proof distinguishes arc support from inclusion of every complete path.
