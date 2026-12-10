# Distinct k-mer count from suffix and LCP arrays

How many distinct substrings of one fixed length $k$ does a string (a genome) have? This page counts them from the rows of the string's suffix array and LCP array. The count is the numerator of the length-sensitive distinct-substring rate used to measure genome complexity.

**Setting.** Let $g = g_1 \cdots g_n$ be a string (a genome) of length $n$ over a finite alphabet, and let $k$ be a length with $1 \le k \le n$. For a string $x$ let $|x|$ be its length and $f(x)$ be its number of (possibly overlapping) occurrences in $g$. A $k$-mer is a string of length $k$, and the $k$-prefix of a suffix is its first $k$ characters. Let $S$ be the suffix array of $g$, so the suffixes $g_{S[1]}\cdots g_n, g_{S[2]}\cdots g_n, \dots$ are in increasing lexicographic order, and let $\mathrm{LCP}[1] = 0$ and, for $2 \le i \le n$, $\mathrm{LCP}[i]$ be the length of the longest common prefix of the suffixes starting at $S[i-1]$ and $S[i]$.

**Lemma.** The number of distinct $k$-mers occurring in $g$ is
$$\lvert\{x : f(x) > 0,\ |x| = k\}\rvert = \lvert\{\, j : S[j] \le n-k+1 \text{ and } \mathrm{LCP}[j] < k \,\}\rvert.$$

## Expansion

The suffix at $S[j]$ has a $k$-prefix iff $S[j] \le n-k+1$. That prefix is new in lexicographic order iff it differs from the $k$-prefix of the previous suffix, i.e. iff $\mathrm{LCP}[j] < k$.

## Sources

- V. Phan, S. Gao, Q. Tran, N. S. Vo, "How genome complexity can explain the difficulty of aligning reads to genomes", BMC Bioinformatics 16 (Suppl 17) (2015) S3, Lemma 2, <https://doi.org/10.1186/1471-2105-16-s17-s3>, PMCID PMC4674900.
