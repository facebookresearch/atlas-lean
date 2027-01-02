# Skipping finalized ranges in the BWT merge

Use the setting and the refinement of the page on [merging multi-string BWTs](merging-multi-string-bwts-with-lcp-computation.md). The claim to be made precise and proved: positions in blocks finalized two or more iterations earlier never change again, so such ranges can be skipped.

## Depends on

- [Merging multi-string BWTs with LCP computation](merging-multi-string-bwts-with-lcp-computation.md)

## Proof depends on

- [Order of the entries after $h$ iterations of the BWT merge](order-of-entries-after-h-iterations-of-the-bwt-merge.md)

## Expansion

Say when a block is finalized, and what an iteration does at a skipped range: the reading position in each $\mathrm{bwt}_j$ has to move on by the number of copies of $j$ in the range. Then state that the iteration with skipped ranges gives the same vectors $Z^{(h)}$ and the same bits.

## Sources

- L. Egidi, F. A. Louza, G. Manzini, G. P. Telles, "External memory BWT and LCP computation for sequence collections with applications", Algorithms for Molecular Biology 14:6 (2019), section "The eGap algorithm" (Phases 1–3), <https://doi.org/10.1186/s13015-019-0140-0>, PMCID: PMC6408864.
