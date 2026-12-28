# The SPR distance can exceed the maximum agreement forest number

Let $X = \{1, 2, 3, 4, 5, 6\}$ and let $T_1$, $T_2$ be the following [unrooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) on $X$, each leaf named by its taxon.

- $T_1$ has internal vertices $a, b, c, d$ and edges $\{1, a\}$, $\{2, a\}$, $\{a, b\}$, $\{3, b\}$, $\{b, c\}$, $\{4, c\}$, $\{c, d\}$, $\{5, d\}$, $\{6, d\}$.
- $T_2$ has internal vertices $p, q, r, s$ and edges $\{2, p\}$, $\{3, p\}$, $\{p, q\}$, $\{1, q\}$, $\{q, r\}$, $\{6, r\}$, $\{r, s\}$, $\{4, s\}$, $\{5, s\}$.

Then the [maximum agreement forest number](tbragreement-forest/maf-number.md) is $m(T_1, T_2) = 1$, while the [SPR distance](spr-distance.md) is $d_{\mathrm{SPR}}(T_1, T_2) \ge 2$. In particular $d_{\mathrm{SPR}}(T_1, T_2) > m(T_1, T_2)$.

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
- [SPR distance](spr-distance.md)
- [Maf Number](tbragreement-forest/maf-number.md)

## Proof depends on

- [The maximum agreement forest number is a metric](tbragreement-forest/maf-number-is-metric.md)
- [Subtree prune and regraft](subtree-prune-and-regraft.md)

## Sources

- B. L. Allen and M. Steel, Subtree transfer operations and their induced metrics on evolutionary trees, Ann. Comb. 5 (2001), 1–15, Figure 3, first box (p. 8), and the sentence after inequality (2.6) (p. 9). <https://doi.org/10.1007/s00026-001-8006-8>; author's copy: <https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/rearrangement.pdf>
