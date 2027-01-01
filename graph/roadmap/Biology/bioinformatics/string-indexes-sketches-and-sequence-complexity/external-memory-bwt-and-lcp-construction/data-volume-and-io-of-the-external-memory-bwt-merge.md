# Data volume and sequential I/Os of the external-memory BWT merge

Use the setting and the refinement of the page on [merging multi-string BWTs](merging-multi-string-bwts-with-lcp-computation.md), with $n$ entries, $\mathrm{maxlcp}=\max_{2\le i\le n}\mathrm{lcp}[i]$ and the average $\mathrm{avelcp}$ of the LCP values. If $h$ is the first index for which the bit $B^{(h)}[i]$ is set, then $\mathrm{lcp}[i]=h-1$. Recording these pairs per value of $h$ and multiway-merging the resulting sorted files yields the LCP array.

This page is for the cost of the merging phase when irrelevant ranges are skipped. Two bounds are to be checked, after the cost model and the convention for small LCP values are fixed:

- $O(n\cdot\mathrm{avelcp})$ items for the data read or written;
- $O(n\cdot\mathrm{maxlcp})$ sequential I/Os overall.

They are not asserted here. Taken literally, the first one fails if all LCP values are $0$ and $n\ge2$, as one iteration still reads all $n$ symbols.

## Depends on

- [Merging multi-string BWTs with LCP computation](merging-multi-string-bwts-with-lcp-computation.md)
- [Skipping finalized ranges in the BWT merge](skipping-finalized-ranges-in-the-bwt-merge.md)

## Proof depends on

- [LCP values from the block starts of the BWT merge](lcp-values-from-block-starts-of-the-bwt-merge.md)

## Expansion

Fix the external-memory model: what an item is, what counts as a sequential I/O, and which arrays stay on disk. Find in the article how the two bounds are meant for small LCP values, and state them with that convention. State the bound for the scans and the one for the merge of the files separately.

## Sources

- L. Egidi, F. A. Louza, G. Manzini, G. P. Telles, "External memory BWT and LCP computation for sequence collections with applications", Algorithms for Molecular Biology 14:6 (2019), section "The eGap algorithm" (Phases 1–3) and its Analysis, <https://doi.org/10.1186/s13015-019-0140-0>, PMCID: PMC6408864.
