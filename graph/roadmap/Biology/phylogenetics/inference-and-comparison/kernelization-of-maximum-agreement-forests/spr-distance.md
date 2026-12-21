# SPR distance

For [unrooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) $T$ and $T'$ on the same set $X$ of taxa, the **SPR distance** $d_{\mathrm{SPR}}(T, T')$ is the least $k \ge 0$ for which there are trees $T = T_0, T_1, \dots, T_k$ on $X$ such that each $T_i$ is [obtained from $T_{i-1}$ by one SPR](subtree-prune-and-regraft.md) and $T_k$ is [isomorphic](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/iso.md) to $T'$. In particular $d_{\mathrm{SPR}}(T, T') = 0$ exactly when $T$ and $T'$ are isomorphic.

## Remarks

The source's claims beyond the statement above. Such a sequence exists for every pair $T, T'$, so the least $k$ is well defined: Allen and Steel (2001, Section 2.3, p. 5) deduce this from Robinson's theorem that the nearest neighbour interchange graph is connected together with their Lemma 2.7, and their Theorem 2.10(1) (p. 6) shows that $n - 3$ SPRs always suffice for trees on $n \ge 4$ taxa.

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
- [Subtree prune and regraft](subtree-prune-and-regraft.md)
- [Isomorphism of unrooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/iso.md)

## Proof depends on

None.

## Sources

- B. L. Allen and M. Steel, Subtree transfer operations and their induced metrics on evolutionary trees, Ann. Comb. 5 (2001), 1–15, Definition 2.6 (p. 5), Section 2.3 (p. 5) and Theorem 2.10(1) (p. 6). <https://doi.org/10.1007/s00026-001-8006-8>; author's copy: <https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/rearrangement.pdf>
