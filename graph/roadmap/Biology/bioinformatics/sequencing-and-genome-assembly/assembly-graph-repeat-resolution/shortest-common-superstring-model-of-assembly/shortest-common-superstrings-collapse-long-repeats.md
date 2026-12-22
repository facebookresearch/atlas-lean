# Shortest common superstrings collapse long repeats

**Statement.** Let $S=\{s_1,\dots,s_m\}$ be a finite set of strings (reads), each of length $\ell$, and let $g$ be a shortest common superstring (SCS) of $S$. A string $r$ occurs in $g$ at location $k$ when $0\le k\le|g|$ and $r$ is a prefix of the string left after deleting the first $k$ letters of $g$; for example, the empty string occurs at $|g|+1$ locations. Then no string $r$ with $|r|>2\ell-2$ occurs in $g$ at two different locations. In other words, a shortest common superstring contains no repeat longer than $2\ell-2$. For $\ell=0$ the bound $2\ell-2=-2$ is negative, so the claim covers every string $r$, the empty one included. In particular, if a common superstring $g_0$ contains two occurrences of a string of length greater than $2\ell-2$, every shortest common superstring of $S$ is strictly shorter than $g_0$.

**Consequence for assembly.** If the true genome contains such a repeat and contains every read, every shortest common superstring of the reads is strictly shorter than the genome. So the SCS formulation of genome assembly is biologically wrong, even when solved exactly and not merely approximated by a greedy heuristic. This motivates spectrum-based formulations, in which the assembly must not introduce $k$-mers absent from the reads, and edge-covering walks in the de Bruijn graph. When repeats make the genome non-unique, it also motivates the shift to outputting only *safe* strings, those present in every solution, such as unitigs and omnitigs.

## Sources

- P. Medvedev, "Modeling Biological Problems in Computer Science: A Case Study in Genome Assembly", arXiv:1706.05429v2 (2018), Section 6, Theorem 1; Sections 7–8 and 10–11 for the assembly context. <https://doi.org/10.48550/arXiv.1706.05429>
