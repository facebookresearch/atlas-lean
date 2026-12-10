# Distinct substring count from the LCP array

How many distinct non-empty substrings does a string (a genome) have? This page expresses that count through the string's suffix array and LCP array. The count is the numerator of the distinct-substring rate, a length-insensitive measure of genome complexity.

**Setting.** Let $g = g_1 \cdots g_n$ be a string (a genome) of length $n$ over a finite alphabet. For a string $x$ let $f(x)$ be its number of (possibly overlapping) occurrences in $g$, so the distinct substrings of $g$ are the non-empty strings $x$ with $f(x) > 0$. Let $S$ be the suffix array of $g$, so the suffixes $g_{S[1]}\cdots g_n, g_{S[2]}\cdots g_n, \dots$ are in increasing lexicographic order, and let $\mathrm{LCP}[1] = 0$ and, for $2 \le i \le n$, $\mathrm{LCP}[i]$ be the length of the longest common prefix of the suffixes starting at $S[i-1]$ and $S[i]$.

**Lemma.** With $x$ ranging over non-empty strings,
$$\lvert\{x : f(x) > 0\}\rvert = \sum_{i=1}^{n} i - \sum_{i=1}^{n} \mathrm{LCP}[i] = \frac{n(n+1)}{2} - \sum_{i=1}^{n} \mathrm{LCP}[i].$$

## Expansion

Every substring is a prefix of some suffix. Within a block of the suffix array whose suffixes share a prefix $s$, the first suffix of the block carries the representative occurrence of $s$ and the others carry repeat occurrences. The $\mathrm{LCP}[i]$ common prefixes of the suffixes at $S[i-1]$ and $S[i]$ are exactly the repeat occurrences charged to position $i$, and each repeat occurrence is charged once. Subtracting all repeat occurrences from the $n(n+1)/2$ substring occurrences leaves one occurrence per distinct substring.

## Sources

- V. Phan, S. Gao, Q. Tran, N. S. Vo, "How genome complexity can explain the difficulty of aligning reads to genomes", BMC Bioinformatics 16 (Suppl 17) (2015) S3, Lemma 1, <https://doi.org/10.1186/1471-2105-16-s17-s3>, PMCID PMC4674900.
