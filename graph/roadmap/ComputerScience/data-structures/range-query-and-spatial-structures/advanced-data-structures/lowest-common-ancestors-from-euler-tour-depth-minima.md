# Lowest common ancestors from Euler-tour depth minima

Let $T$ be a nonempty rooted ordered tree with $n$ vertices. Use the vertices themselves as labels, or use distinct labels for distinct vertices. Start a depth-first tour at the root, record the root, and then record the destination of every edge traversal, including each return to a parent. Write $E_0,\ldots,E_{2n-2}$ for the recorded vertices and $D_i$ for their depths, measured in edges from the root.

For vertices $u,v$, let $a$ and $b$ be the smaller and larger of their first occurrence indices in $E$. The lowest common ancestor is the deepest vertex on both root-to-vertex paths, with a vertex counted as its own ancestor. If $a\le i\le b$ and $D_i$ is minimum over those indices, then $E_i$ is the lowest common ancestor of $u$ and $v$. Ties may change the index but not the returned vertex. This includes $u=v$, when the interval contains just one visit.

## Expansion

Statement prerequisites:

- [Rooted ordered tree](../../disjoint-sets-and-dynamic-trees/euler-tour-tree/tree.md)
- [Depth-annotated Euler tour](../../disjoint-sets-and-dynamic-trees/depth-annotated-euler-tours/depth-tour.md)

Proof prerequisites:

- [The node equation for the depth-annotated tour](../../disjoint-sets-and-dynamic-trees/depth-annotated-euler-tours/depth-tour-node.md)
- [Length of the depth-annotated tour](../../disjoint-sets-and-dynamic-trees/depth-annotated-euler-tours/depth-tour-length-add-one.md)
- [Forgetting depths gives the Euler tour](../../disjoint-sets-and-dynamic-trees/depth-annotated-euler-tours/map-fst-depth-tour.md)
- [The Euler tour visits exactly the vertices of the tree](../../disjoint-sets-and-dynamic-trees/euler-tour-tree/mem-tour-iff.md)

## Proof sketch

Forgetting the depths gives the Euler tour, which visits every vertex, so both first occurrence indices exist. Write $w$ for the lowest common ancestor. Both endpoint visits lie in the contiguous tour of the subtree rooted at $w$, so the interval never visits a vertex shallower than $w$, or a different vertex at the same depth. If $w$ is an endpoint, it already occurs in the interval. Otherwise, the endpoints lie in two different child subtrees of $w$. The tour returns to $w$ when it finishes the earlier child subtree, before entering the later one. Thus the interval contains $w$, and precisely its visits attain the minimum depth.

## Sources

- M. A. Bender and M. Farach-Colton, [The LCA Problem Revisited](https://www3.cs.stonybrook.edu/~bender/newpub/BenderFa00-lca.pdf), *LATIN 2000*, §2, Lemma 3, Observation 4 and the tour convention in footnote 1.
