# I/O cost of eGap BWT merging

This page is about the cost of the merging phase of the eGap algorithm, which merges multi-string BWTs in external memory and computes LCP values: how many iterations it runs and how much data and sequential I/O it uses.

**Setting.** For sequences $s_1,\dots,s_k$ terminated by end-markers &#36;<sub>1</sub> &lt; … &lt; &#36;<sub>k</sub> smaller than all other symbols, the multi-string BWT $\mathrm{bwt}_{1\cdots k}$ lists each symbol in the lexicographic order of its context (the suffix following it in its own string), and $\mathrm{lcp}_{1\cdots k}[i]$ is the longest common prefix of the contexts of entries $i-1$ and $i$. The total length $n$ is the sum of the lengths of the sequences. The merging phase merges BWTs $\mathrm{bwt}_1,\dots,\mathrm{bwt}_k$ of sub-collections by Gap iterations $h=1,2,\dots$. Each iteration obtains an interleaving vector $Z^{(h)}$ from $Z^{(h-1)}$ by one sequential scan, and a bit array $B$ marks the starts of blocks of entries sharing their first $h$ context symbols. Irrelevant ranges are ranges of positions in blocks finalized (their $B$ bits first set) two or more iterations earlier, which the scan skips. $\mathrm{avelcp}$ is the arithmetic average of the entries of the final LCP array.

**Theorem.** The number of iterations is $\mathrm{maxlcp}=\max_i\mathrm{lcp}_{1\cdots k}[i]$. Skipping irrelevant ranges, the data read or written is $O(n\cdot\mathrm{avelcp})$ items, and the merging phase performs $O(n\cdot\mathrm{maxlcp})$ sequential I/Os overall, where $n$ is the total length.

## Sources

- L. Egidi, F. A. Louza, G. Manzini, G. P. Telles, "External memory BWT and LCP computation for sequence collections with applications", Algorithms for Molecular Biology 14:6 (2019), section "The eGap algorithm", Analysis, <https://doi.org/10.1186/s13015-019-0140-0>, PMCID: PMC6408864.
