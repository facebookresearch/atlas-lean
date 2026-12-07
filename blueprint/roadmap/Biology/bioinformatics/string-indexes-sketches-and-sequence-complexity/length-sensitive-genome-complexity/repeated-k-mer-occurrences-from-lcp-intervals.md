# Repeated k-mer occurrences from LCP intervals

How many positions of a string (a genome) start an occurrence of a substring of length $k$ that occurs at least twice? This page counts these repeated occurrences from runs in the string's LCP array. The count is the numerator of the length-sensitive repeat rate used to measure genome complexity.

**Setting.** Let $g = g_1 \cdots g_n$ be a string (a genome) of length $n$ over a finite alphabet, and let $k$ be a length with $1 \le k \le n$. For a string $x$ let $|x|$ be its length and $f(x)$ be its number of (possibly overlapping) occurrences in $g$. A $k$-mer is a string of length $k$, and the $k$-prefix of a suffix is its first $k$ characters. Let $S$ be the suffix array of $g$, so the suffixes $g_{S[1]}\cdots g_n, g_{S[2]}\cdots g_n, \dots$ are in increasing lexicographic order, and let $\mathrm{LCP}[1] = 0$ and, for $2 \le i \le n$, $\mathrm{LCP}[i]$ be the length of the longest common prefix of the suffixes starting at $S[i-1]$ and $S[i]$.

**Lemma.** Let $I_k$ be the set of maximal index intervals $[i,j]$, $2 \le i \le j \le n$, with $\mathrm{LCP}[u] \ge k$ for all $i \le u \le j$ (maximal: $\mathrm{LCP}[i-1] < k$ and, if $j < n$, $\mathrm{LCP}[j+1] < k$). Then, with the left sum over the $k$-mers $x$ that occur at least twice in $g$,
$$\sum_{|x| = k,\ f(x) > 1} f(x) = \sum_{[i,j] \in I_k} (j - i + 2).$$

## Expansion

Suffixes sharing a $k$-prefix are consecutive in $S$. A maximal run $\mathrm{LCP}[i..j] \ge k$ links the $j-i+2$ suffixes $S[i-1], \dots, S[j]$, which are exactly the occurrences of one repeated $k$-mer.

## Sources

- V. Phan, S. Gao, Q. Tran, N. S. Vo, "How genome complexity can explain the difficulty of aligning reads to genomes", BMC Bioinformatics 16 (Suppl 17) (2015) S3, Lemma 3, <https://doi.org/10.1186/1471-2105-16-s17-s3>, PMCID PMC4674900.
