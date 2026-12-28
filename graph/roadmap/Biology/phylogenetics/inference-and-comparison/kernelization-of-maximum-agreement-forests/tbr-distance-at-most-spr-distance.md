# The TBR distance is at most the SPR distance

For [unrooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) $T$ and $T'$ on the same set $X$ of taxa, the [TBR distance](tbragreement-forest/tbr-dist.md) is at most the [SPR distance](spr-distance.md):

$$
d_{\mathrm{TBR}}(T, T') \le d_{\mathrm{SPR}}(T, T').
$$

## Remarks

The source's claims beyond the statement above. The same lemma bounds the SPR distance by the nearest neighbour interchange distance, and also gives $d_{\mathrm{SPR}}(T, T') \le 2\,d_{\mathrm{TBR}}(T, T')$, by carrying out each TBR as two SPRs (Allen and Steel 2001, Lemma 2.7(2), p. 5).

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
- [SPR distance](spr-distance.md)
- [Tbr Dist](tbragreement-forest/tbr-dist.md)

## Proof depends on

- [Every SPR is a TBR](spr-moves-are-tbr-moves.md)
- [TBRReach In](tbragreement-forest/tbrreach-in.md)

## Sources

- B. L. Allen and M. Steel, Subtree transfer operations and their induced metrics on evolutionary trees, Ann. Comb. 5 (2001), 1–15, Lemma 2.7(2a) (p. 5). <https://doi.org/10.1007/s00026-001-8006-8>; author's copy: <https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/rearrangement.pdf>
