# Distinct substring count from the LCP array

How many distinct non-empty substrings does a string (a genome) have? This page expresses that count through the string's suffix array and LCP array. The count is the numerator of the distinct-substring rate, a length-insensitive measure of genome complexity.

**Setting.** Let $g = g_1 \cdots g_n$ be a string (a genome) of length $n$ over a finite alphabet. For a string $x$ let $f(x)$ be its number of (possibly overlapping) occurrences in $g$, so the distinct substrings of $g$ are the non-empty strings $x$ with $f(x) > 0$. Let $S$ be the suffix array of $g$, so the suffixes $g_{S[1]}\cdots g_n, g_{S[2]}\cdots g_n, \dots$ are in increasing lexicographic order, and let $\mathrm{LCP}[1] = 0$ and, for $2 \le i \le n$, $\mathrm{LCP}[i]$ be the length of the longest common prefix of the suffixes starting at $S[i-1]$ and $S[i]$.

**Lemma.** With $x$ ranging over non-empty strings,

$$\lvert\{x : f(x) > 0\}\rvert = \sum_{i=1}^{n} i - \sum_{i=1}^{n} \mathrm{LCP}[i] = \frac{n(n+1)}{2} - \sum_{i=1}^{n} \mathrm{LCP}[i].$$

## Remarks

The source's claims beyond the statement above. The source measures the complexity of a genome $g$ of length $n$ by the distinct-substring rate $D(g) = 2\lvert\{x : f(x) > 0\}\rvert/(n(n+1))$ and, for a length $1 \le k \le n$, by the length-sensitive rates $D_k(g)$, the fraction of the $n-k+1$ positions that start the first occurrence of a distinct $k$-mer, and $R_k(g)$, the fraction of positions covered by $k$-mers that occur at least twice (Methods, “I-complexity and D-complexity”; “Length-sensitive measures of complexity”). If $C(k,r)$ is the number of distinct $k$-mers occurring exactly $r$ times, then $(n-k+1)R_k(g) = \sum_{r>1} r\,C(k,r)$; the source prints “Therefore, $R_k=\sum_{r>1}r\cdot C(k,r)$”, without the factor $n-k+1$ that its definition of $R_k$ requires (Methods, “Length-sensitive measures of complexity”). Given the suffix and LCP arrays, which can be constructed in linear time, $D(g)$, $D_k(g)$ and $R_k(g)$ can be computed in linear time and space (Methods, “I-complexity and D-complexity”; “Length-sensitive measures of complexity”). For most of the ten short-read aligners tested on $100$ genomic sequences, $D_k$ and $R_k$ with $k$ very close to, and at most, the read length correlate with alignment precision and recall with coefficients of approximately $0.95$, while $D$ shows no correlation with performance; repeats of length close to the read length make reads harder to align (Methods; Results, Figs 2–4).

## Sources

- V. Phan, S. Gao, Q. Tran, N. S. Vo, "How genome complexity can explain the difficulty of aligning reads to genomes", BMC Bioinformatics 16 (Suppl 17) (2015) S3, Lemma 1; Methods, “I-complexity and D-complexity” and “Length-sensitive measures of complexity” (the definitions of $D$, $D_k$ and $R_k$, the identity for $R_k$, linear-time computation); Methods (relating genome complexity to alignment performance); Results (“Aligners and genomic data”; “Correlation between genome complexity and alignment performance”, Figs 2–4), <https://doi.org/10.1186/1471-2105-16-s17-s3>, PMCID PMC4674900.
