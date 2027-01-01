# Order of the entries after $h$ iterations of the BWT merge

Use the setting and the refinement of the page on [merging multi-string BWTs](merging-multi-string-bwts-with-lcp-computation.md): words with ordered end-markers, distributed over $k$ sub-collections with the BWTs $\mathrm{bwt}_1,\dots,\mathrm{bwt}_k$, and the interleaving vectors $Z^{(h)}$. These are defined for every $h\ge0$, also beyond the iteration at which the merge stops, and $h\ge0$ is any integer here. Read $Z^{(h)}$ from left to right and let the $i$-th occurrence of $j$ stand for the entry $\mathrm{bwt}_j[i]$; an occurrence beyond the length of $\mathrm{bwt}_j$ would stand for no entry. The length-$h$ context of an entry consists of the first $h$ symbols of its context, or of the whole context, with the end-marker of its word at the end, if this is shorter.

**Property 1.** The entries obtained in this way are all the entries of the collection, each exactly once. The $i_1$-th occurrence of $j_1$ precedes the $i_2$-th occurrence of $j_2$ if and only if the length-$h$ context of $\mathrm{bwt}_{j_1}[i_1]$ is lexicographically smaller than that of $\mathrm{bwt}_{j_2}[i_2]$, or they are equal and $j_1<j_2$, or they are equal, $j_1=j_2$ and $i_1<i_2$.

Sorting by length-$h$ contexts is obtained from sorting by length-$(h-1)$ contexts the way radix sort extends a sorted prefix: the symbol $c$ preceding a context in the BWT is the first symbol of the next-longer context, so scanning in the current order and appending each entry to bucket $c$ orders entries by $c$ followed by the previous order.

## Sources

- L. Egidi, F. A. Louza, G. Manzini, G. P. Telles, "External memory BWT and LCP computation for sequence collections with applications", Algorithms for Molecular Biology 14:6 (2019), Background (Equations 1–3 and Property 1), <https://doi.org/10.1186/s13015-019-0140-0>, PMCID: PMC6408864.
