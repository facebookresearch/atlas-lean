# Merging multi-string BWTs with LCP computation

**Setting.** Let $s_1,\dots,s_m$ be words over a finite ordered alphabet (e.g. sequencing reads), terminated by end-markers $\$_1<\dots<\$_m$ smaller than all letters. The *entries* (rows) of the collection are the positions in the terminated words, the positions of the end-markers included; let $n$ be their number. The *context* of an entry is the suffix of its terminated word that starts at its position, so it ends with the end-marker of that word. The *preceding symbol* of an entry is the symbol just before its position; for the first position of a word, whose context is the whole terminated word, it is the end-marker of that word. No two entries have the same context. The multi-string BWT of the collection lists the preceding symbols of the entries in the lexicographic order of their contexts. For $2\le i\le n$, $\mathrm{lcp}[i]$ is the length of the longest common prefix of the contexts of the entries $i-1$ and $i$ in this order.

Distribute the words in any way over sub-collections $1,\dots,k$ and let $\mathrm{bwt}_1,\dots,\mathrm{bwt}_k$ be their multi-string BWTs, with the end-markers ordered as in the whole collection. Their symbols are already sorted by context within each input, so building the BWT of the whole collection amounts to merging them.

**Refinement.** The interleaving vectors $Z^{(h)}$ are defined for every $h\ge0$, each divided into blocks. The vector $Z^{(0)}$ is one block, with $|\mathrm{bwt}_1|$ copies of $1$, then $|\mathrm{bwt}_2|$ copies of $2$, and so on; if there are no entries, it has no block. For $h\ge1$ read $Z^{(h-1)}$ in one sequential scan. For each number $j$ that is read, take the next unread symbol $c$ of $\mathrm{bwt}_j$ and append $j$ to the bucket of $c$; in each bucket a new block starts whenever the scan has entered a new block of $Z^{(h-1)}$. The vector $Z^{(h)}$ lists the buckets in the order of the symbols. For $2\le i\le n$ the bit $B^{(h)}[i]$ is set if a block of $Z^{(h)}$ starts at position $i$.

**Merge.** The merge computes $Z^{(0)},Z^{(1)},\dots$ one after the other and stops early: it stops at the first $h\ge0$ for which all bits $B^{(h)}[i]$ with $2\le i\le n$ are set, or at $h=n$. Every position $i$ with $2\le i\le n$ has a counter that starts at $0$ and grows by one in each iteration $h\ge1$ that the merge performs and after which $B^{(h)}[i]$ is not set.

**Theorem.** Let $h=0$ if $n\le1$, and $h=1+\max_{2\le i\le n}\mathrm{lcp}[i]$ otherwise. The merge stops after exactly $h$ iterations. Reading $Z^{(h)}$ from left to right and taking for each $j$ the next unread symbol of $\mathrm{bwt}_j$ gives the multi-string BWT of the whole collection, and the counter of every position $i$ with $2\le i\le n$ is $\mathrm{lcp}[i]$.

## Related results

- [Order of the entries after $h$ iterations of the BWT merge](order-of-entries-after-h-iterations-of-the-bwt-merge.md)
- [LCP values from the block starts of the BWT merge](lcp-values-from-block-starts-of-the-bwt-merge.md)

## Sources

- L. Egidi, F. A. Louza, G. Manzini, G. P. Telles, "External memory BWT and LCP computation for sequence collections with applications", Algorithms for Molecular Biology 14:6 (2019), Background (Equations 1–3 and Property 1), section "The eGap algorithm" (Phases 1–3) and its Analysis, <https://doi.org/10.1186/s13015-019-0140-0>, PMCID: PMC6408864.
