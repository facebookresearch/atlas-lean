# External-memory overlap graph construction

This page concerns building the overlap graph of a large set of reads when the index structures of the reads are kept on disk and can only be scanned in order. It asks how many records must be read to compute the graph.

**Definitions.** Let $R=\{r_1,\dots,r_m\}$ be a substring-free set of reads (strings over $\{A,C,G,T\}$) of total length $n$, no read longer than $l$. Two reads $r_i,r_j$ *overlap* if a nonempty suffix $ov_{i,j}$ of $r_i$ equals a prefix of $r_j$; write $r_i=lx_{i,j}\,ov_{i,j}$, with left extension $lx_{i,j}$. The **overlap graph** $G_O=(R,A)$ has an arc $(r_i,r_j)$ labeled $lx_{i,j}$ for every overlapping pair.

**Index files.** Each read is followed by an end marker, which is a symbol outside the alphabet that is smaller than every letter. The generalized suffix array $\mathrm{SA}$ of $R$ lists all suffixes of the reads in lexicographic order, so $\mathrm{SA}[i]=(k,j)$ when the $k$-long suffix of read $r_j$ is the $i$-th smallest suffix. The LCP array has $\mathrm{LCP}[i]$ equal to the length of the longest common prefix of the $i$-th and the $(i-1)$-th smallest suffixes. The Burrows–Wheeler transform $B$ of $R$ has $B[i]$ equal to the character that precedes the $i$-th smallest suffix in its read, or the end marker when that suffix is the whole read. A *record* is one entry of one of these files or of a file that the algorithm writes.

**Theorem.** Given the Burrows–Wheeler transform, generalized suffix array and LCP array of $R$ as sequential files, the overlap graph can be computed by reading sequentially $(3+6l)n$ records.

This I/O cost matches that of BCRext, the most efficient known external-memory construction of the BWT, generalized suffix array and LCP array, and the construction accesses disk only by sequential scans.

## Expansion

For a string $S$, the reads having $S$ as a suffix and those having $S$ as a prefix form contiguous intervals of the sorted suffixes, so the set of arcs with overlap $S$ is the product of two BWT intervals. Write $q(S)=[b,e)$ for the interval of sorted suffixes that begin with $S$, $C(\sigma)$ for the number of characters of $B$ smaller than $\sigma$, and $\mathrm{Occ}(\sigma,i)$ for the number of occurrences of $\sigma$ before position $i$ of $B$. Then backward extension $q(\sigma S)=[C(\sigma)+\mathrm{Occ}(\sigma,b)+1,\ C(\sigma)+\mathrm{Occ}(\sigma,e))$ grows candidate overlaps one character at a time, so each of at most $l$ rounds scans the BWT and the current interval lists once.

## Sources

- Paola Bonizzoni, Gianluca Della Vedova, Yuri Pirola, Marco Previtali, Raffaella Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520 (2014), Corollary 25, <https://doi.org/10.48550/arXiv.1405.7520>.
