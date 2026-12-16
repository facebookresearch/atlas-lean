# Shortest common superstrings collapse long repeats

**Statement.** Let $S=\{s_1,\dots,s_m\}$ be a set of strings (reads), each of length $\ell$, and let $g$ be a shortest common superstring (SCS) of $S$. Then no string $r$ with $|r|>2\ell-2$ occurs in $g$ at two different locations. In other words, a shortest common superstring contains no repeat longer than $2\ell-2$. The threshold $2\ell-2$ is interpreted as an integer, so when $\ell=0$ it includes the empty repeat. In particular, if a common superstring $g_0$ contains two occurrences of a string of length greater than $2\ell-2$, every shortest common superstring of $S$ is strictly shorter than $g_0$.

**Consequence for assembly.** If the true genome contains such a repeat and contains every read, every shortest common superstring of the reads is strictly shorter than the genome. So the SCS formulation of genome assembly is biologically wrong, even when solved exactly and not merely approximated by a greedy heuristic. This motivates spectrum-based formulations, in which the assembly must not introduce $k$-mers absent from the reads, and edge-covering walks in the de Bruijn graph. When repeats make the genome non-unique, it also motivates the shift to outputting only *safe* strings, those present in every solution, such as unitigs and omnitigs.

## Expansion

If $\ell=0$, the empty string is a common superstring, so every shortest one is empty. A string with a repeat at two distinct offsets cannot be empty. Now suppose $\ell\ge1$ and that $g$ contains two occurrences of a repeat $r$ with $|r|>2\ell-2$. Write $r=xyz$ with $|x|=|z|=\ell-1$ and $|y|\ge1$. Form $g'$ by deleting $y$ from the second occurrence, which replaces it by $xz$. Every read whose occurrence in $g$ avoids the deleted $y$ is still a substring of $g'$. A read overlapping the deleted $y$ has length $\ell=|x|+1=|z|+1$, so it fits inside the later copy of $r$. Let the two starts be $i<j$ and write $d=j-i$. The read starts at some offset $o$ within the later copy. Overlap makes positions $d$ apart in the repeat agree wherever both are defined. Thus the same window starts in the earlier copy at $o\bmod d$ (which is just $o$ if the copies do not overlap). Its start is at most $j-1$, so its last position is at most $j+\ell-2$, before the first deletion at $j+\ell-1$. Thus the shorter string still contains all reads, contradicting minimality.

The deletion argument follows Medvedev, Section 6, Theorem 1, with the periodicity step from `Cslib.Bioinformatics.Assembly.SuperstringRepeats.isShortestCommonSuperstring_collapses_long_repeats`.

## Sources

- P. Medvedev, "Modeling Biological Problems in Computer Science: A Case Study in Genome Assembly", arXiv:1706.05429v2 (2018), Section 6, Theorem 1; Sections 7–8 and 10–11 for the assembly context. <https://doi.org/10.48550/arXiv.1706.05429>
