# Depth and short quartets of a binary tree

Let $T$ be an [unrooted binary tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) with $n \ge 4$ labelled leaves: every vertex that is not a leaf has degree $3$. An edge is internal if none of its endpoints is a leaf.

**Depth.** If an edge $e = \{u, v\}$ is deleted, two trees remain, one with root $u$ and one with root $v$. For an internal edge $e$ let $d_1(e)$ and $d_2(e)$ be the numbers of edges on a shortest path from the root to a leaf in these two trees. The depth of $T$ is

$$
\operatorname{depth}(T) = \max_e \max(d_1(e), d_2(e)),
$$

where $e$ runs over the internal edges.

**Short quartets.** Four leaves of $T$ form a short quartet if the smallest subtree that contains them consists of one internal edge $e$ of $T$ and four paths from the endpoints of $e$ to the leaves, two at each endpoint, which have at most $\operatorname{depth}(T) + 1$ edges each and have only their first vertices in common.

Any two leaves of a short quartet are joined by a path of at most $2 \operatorname{depth}(T) + 3$ edges. If a rooted binary tree has no leaf at a distance less than $d$ from its root, then it has at least $2^d$ leaves. So $\operatorname{depth}(T) \le \log_2 n$ for every $T$, and for a balanced tree the depth has this order.

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)

## Proof depends on

None.

## Related results

- [Every internal edge of a binary tree has a short quartet around it](every-internal-edge-has-a-short-quartet.md), with the bound for the distance of two leaves of a short quartet
- [The depth of a binary tree is at most logarithmic in the number of its leaves](the-depth-of-a-binary-tree-is-at-most-logarithmic.md), with the depth of balanced trees

## Expansion

The facts at the end of the statement have pages of their own, listed under Related results. It remains to compare the definitions of the depth and of short quartets with the source.

## Related topics

- [Is Short Quartet](../../splits-and-quartets/guide-tree-merger-for-disjoint-tree-merging/strict-consensus-merger-of-subset-trees/is-short-quartet.md): the version for trees with edge lengths, with nearest leaves

## Sources

- P. L. Erdős, M. A. Steel, L. A. Székely and T. J. Warnow, "A few logs suffice to build (almost) all trees (I)", *Random Struct. Algorithms* 14 (1999), 153–184, <https://doi.org/10.1002/(sici)1098-2418(199903)14:2%3C153::aid-rsa3%3E3.0.co;2-r>, Section 2 (not read; unverified), for the depth and for short quartets.
