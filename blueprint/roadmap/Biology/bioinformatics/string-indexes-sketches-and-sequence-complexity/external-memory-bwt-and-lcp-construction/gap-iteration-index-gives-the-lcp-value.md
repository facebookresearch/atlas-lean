# Gap iteration index gives the LCP value

This page is about how the eGap algorithm obtains the LCP array of a sequence collection while it merges multi-string BWTs with Gap iterations. It answers which LCP value belongs to a position, given the iteration in which a block boundary first appears there.

**Setting.** For sequences $s_1,\dots,s_k$ terminated by end-markers &#36;<sub>1</sub> &lt; … &lt; &#36;<sub>k</sub> smaller than all other symbols, the multi-string BWT $\mathrm{bwt}_{1\cdots k}$ lists each symbol in the lexicographic order of its context (the suffix following it in its own string), and $\mathrm{lcp}_{1\cdots k}[i]$ is the longest common prefix of the contexts of entries $i-1$ and $i$. The Gap algorithm builds $\mathrm{bwt}_{1\cdots k}$ by merging BWTs $\mathrm{bwt}_1,\dots,\mathrm{bwt}_k$ of sub-collections in iterations $h=1,2,\dots$. Iteration $h$ produces an interleaving vector $Z^{(h)}$ that orders the symbols by their length-$h$ context, that is, by the first $h$ symbols of their context. A bit array $B$ marks the starts of blocks of entries sharing their length-$h$ context. Before the first iteration all symbols form one block, so only $B[1]$ and $B[n+1]$ are set, where $n$ is the total length of the sequences.

**Proposition.** If $B[i]$ is first set during iteration $h$, then $\mathrm{lcp}_{1\cdots k}[i]=h-1$. Recording these pairs $(i,h-1)$ per value of $h$ and multiway-merging the resulting sorted files yields the LCP array.

## Expansion

A block boundary that appears only at iteration $h$ separates two contexts agreeing on exactly $h-1$ symbols, which is why the iteration index gives the LCP value without any extra string comparisons.

## Sources

- L. Egidi, F. A. Louza, G. Manzini, G. P. Telles, "External memory BWT and LCP computation for sequence collections with applications", Algorithms for Molecular Biology 14:6 (2019), section "The eGap algorithm", Phase 2: BWT merging and LCP computation, and Phase 3: LCP merging, <https://doi.org/10.1186/s13015-019-0140-0>, PMCID: PMC6408864.
