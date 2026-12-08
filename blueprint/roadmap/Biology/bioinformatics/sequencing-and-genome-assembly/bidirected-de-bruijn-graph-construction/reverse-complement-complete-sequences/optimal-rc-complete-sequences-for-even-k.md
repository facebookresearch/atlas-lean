# Optimal RC complete sequences for even k

For even $k$, palindromic $k$-mers stop the odd-$k$ construction from applying directly. This page asks how an RC complete sequence of minimum length can be built for even $k$, and how fast.

Work over the DNA alphabet $\{A,C,G,T\}$ with complement $A \leftrightarrow T$, $C \leftrightarrow G$; $\mathrm{RC}(s)$ is $s$ reversed and complemented, and $s$ is a *palindrome* if $\mathrm{RC}(s) = s$. Measure the length of a sequence by its number of $k$-mers (a sequence of length $t$ has $t + k - 1$ letters). A sequence $s$ is *RC complete of order $k$* if for every $k$-mer $x$ at least one of $x$, $\mathrm{RC}(x)$ occurs in $s$; it is *optimal* if no RC complete sequence of order $k$ is shorter.

The *de Bruijn graph of order $k-1$* has the $4^{k-1}$ sequences of $k-1$ letters as vertices and, for each $k$-mer $x$, one edge from the first $k-1$ letters of $x$ to the last $k-1$ letters of $x$; its *size* is its number of vertices plus its number of edges. The *overlap* of two sequences $a$, $b$ is the longest suffix of $a$ that is also a prefix of $b$. A *maximum-weight matching of palindrome overlaps* pairs the ends of the palindromic edges (vertices left with more incoming than outgoing edges with vertices left with more outgoing than incoming edges once each palindromic edge is doubled) so that the total length of the overlaps of the paired vertices is largest; each pair is then joined by a shortest path. *Augmenting* the graph means adding the edges of these paths to it.

**Theorem.** Let $k$ be even. Augmenting the de Bruijn graph of order $k-1$ with paths that connect the palindromic $k$-mers in pairs, chosen by a maximum-weight matching of palindrome overlaps, gives an optimal RC complete sequence in time polynomial in the size of the de Bruijn graph of order $k-1$.

## Depends on

- [De Bruijn multigraph of a string](../../de-bruijn-graph-genome-assembly/de-bruijn-edges.md)

## Proof depends on

- [De Bruijn multigraph of a string](../../de-bruijn-graph-genome-assembly/de-bruijn-edges.md)
- [Linear-time optimal RC complete sequence, odd k](linear-time-optimal-rc-complete-sequence-odd-k.md)

## Expansion

For even $k$ the palindromic edges are self-paired, so extra edges must be added; pairing palindromes along shortest connecting paths, and decomposing matching cycles into cycles through exactly two palindromes, keeps the added edges in reverse-complement pairs without losing optimality.

## Sources

- Y. Orenstein, R. Shamir, "Design of shortest double-stranded DNA sequences covering all k-mers with applications to protein-binding microarrays and synthetic enhancers", *Bioinformatics* (2013), Section 3.3.2, Theorem 5, <https://doi.org/10.1093/bioinformatics/btt230> (PMC3694677).
