# k-mer completeness

Let the assembly and the reads be finite multisets of sequences over an alphabet with decidable equality. For a nonnegative integer $k$, take all windows of $k$ consecutive letters within each sequence. Compare these $k$-mers as words, without identifying reverse complements. For $k=0$ a sequence of length $n$ contributes $n+1$ empty words.

For each distinct read $k$-mer $w$, let $m(w)$ count its occurrences across all read windows, including overlaps. Write $h(x)$ for the number of distinct read $k$-mers with $m(w)=x$. Assume that the histogram rises somewhere after multiplicity one and take the first such rise:

$$x^* = \min\{x\in\mathbb{N}: x\ge 2,\ h(x-1)<h(x)\}.$$

The set $R$ of reliable read $k$-mers consists of those with $m(w)\ge x^*$. Since $h(x^*)>0$, [this set is nonempty](reliable-kmers-nonempty.md). Let $A$ be the set of distinct assembly $k$-mers. The **$k$-mer completeness** is the real number

$$\frac{|R\cap A|}{|R|}.$$

Each reliable word counts once, regardless of how often it occurs in either collection. An assembly with no windows has completeness zero. In contrast, the [consensus quality value](k-mer-consensus-quality-value.md) counts assembly windows with multiplicity.

## Sources

- A. Rhie, B. P. Walenz, S. Koren and A. M. Phillippy, *Merqury: reference-free quality, completeness, and phasing assessment for genome assemblies*, Genome Biology 21 (2020), 245, Methods, “K-mer completeness” (not read; unverified), <https://doi.org/10.1186/s13059-020-02134-9>.
