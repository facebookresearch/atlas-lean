# LCP values from the block starts of the BWT merge

Use the setting and the refinement of the page on [merging multi-string BWTs](merging-multi-string-bwts-with-lcp-computation.md), with $n$ entries, the vectors $Z^{(h)}$ for every $h\ge0$, also beyond the iteration at which the merge stops, and the bits $B^{(h)}[i]$, $2\le i\le n$, that mark the starts of the blocks of $Z^{(h)}$. The blocks of $Z^{(h)}$ consist of the entries that share their length-$h$ context.

For every $h\ge0$ and every $i$ with $2\le i\le n$, the bit $B^{(h)}[i]$ is set if and only if $\mathrm{lcp}[i]<h$. So if $h\ge1$ is the first index for which $B^{(h)}[i]$ is set, then $\mathrm{lcp}[i]=h-1$.

A block boundary that appears only at iteration $h$ separates two contexts agreeing on exactly $h-1$ symbols, which is why the iteration index gives the LCP value without any extra string comparisons.

## Sources

- L. Egidi, F. A. Louza, G. Manzini, G. P. Telles, "External memory BWT and LCP computation for sequence collections with applications", Algorithms for Molecular Biology 14:6 (2019), section "The eGap algorithm" (Phases 1–3), <https://doi.org/10.1186/s13015-019-0140-0>, PMCID: PMC6408864.
