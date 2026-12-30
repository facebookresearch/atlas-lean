# The short quartets determine a binary tree

Let $T$ be a binary tree with $n \ge 4$ labelled leaves. Each internal edge $e$ of $T$ has [short quartets](depth-and-short-quartets-of-a-binary-tree.md) around it: choose a nearest leaf in each of the four subtrees that are attached to the endpoints of $e$. Let $T'$ be a binary tree with the same leaves. If $T'$ [displays](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/displays-quartet.md) the split $ab | cd$ of every short quartet $\{a, b, c, d\}$ of $T$, then $T' = T$.

One quartet for each internal edge is enough if the choices fit together. For every internal edge $e$ and each of the four subtrees at $e$ take the leaf that has the smallest label among the nearest leaves. The $n - 3$ quartets obtained in this way determine $T$.

## Depends on

- [Depth and short quartets of a binary tree](depth-and-short-quartets-of-a-binary-tree.md)
- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
- [Tree displaying a quartet](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/displays-quartet.md)

## Proof depends on

- [Depth and short quartets of a binary tree](depth-and-short-quartets-of-a-binary-tree.md)

## Expansion

First find the place of the statement in the literature. A good expansion removes a leaf of a pair of neighboring leaves and uses induction on $n$.

## Related topics

- [An unrooted binary tree is determined by its quartets](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/iso-of-displays-quartet-iff.md)

## Sources

- P. L. Erdős, M. A. Steel, L. A. Székely and T. J. Warnow, "A few logs suffice to build (almost) all trees (I)", *Random Struct. Algorithms* 14 (1999), 153–184, <https://doi.org/10.1002/(sici)1098-2418(199903)14:2%3C153::aid-rsa3%3E3.0.co;2-r>, Section 2 (not read; unverified), for quartets chosen in this way at the internal edges.

The proof is derived here.
