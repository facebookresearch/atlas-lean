# Odd-k optimality via reverse-complementary paths

For odd $k$, which RC complete sequences reach the counting lower bound on length? This page answers that question in terms of paths in the de Bruijn graph of order $k-1$.

Work over the DNA alphabet $\{A,C,G,T\}$ with complement $A \leftrightarrow T$, $C \leftrightarrow G$; $\mathrm{RC}(s)$ is $s$ reversed and complemented. Measure the length of a sequence by its number of $k$-mers (a sequence of length $t$ has $t + k - 1$ letters). A sequence $s$ is *RC complete of order $k$* if for every $k$-mer $x$ at least one of $x$, $\mathrm{RC}(x)$ occurs in $s$. For odd $k$ every RC complete sequence of order $k$ has length at least $4^k/2$ ([Length lower bound for RC complete sequences](length-lower-bound-for-rc-complete-sequences.md)); a sequence *attains the bound* if its length is $4^k/2$.

The *de Bruijn graph of order $k-1$* has the $4^{k-1}$ sequences of $k-1$ letters as vertices and, for each $k$-mer $x$, one edge from the first $k-1$ letters of $x$ to the last $k-1$ letters of $x$; so each $k$-mer is an edge. A sequence $s$ *corresponds* to the path whose edges are the $k$-mers of $s$ in the order they occur. Two paths are *edge-disjoint* if no edge lies on both.

**Theorem.** Let $k$ be odd. An RC complete sequence $s$ attains the bound if and only if $s$ and $\mathrm{RC}(s)$ correspond to two edge-disjoint paths without repeated edges in the de Bruijn graph of order $k-1$ that together cover all its edges.

## Depends on

- [De Bruijn multigraph of a string](../../de-bruijn-graph-genome-assembly/de-bruijn-edges.md)
- [Length lower bound for RC complete sequences](length-lower-bound-for-rc-complete-sequences.md)

## Proof depends on

- [De Bruijn multigraph of a string](../../de-bruijn-graph-genome-assembly/de-bruijn-edges.md)
- [Length lower bound for RC complete sequences](length-lower-bound-for-rc-complete-sequences.md)

## Expansion

In the de Bruijn graph of order $k-1$ each $k$-mer is an edge, every vertex has in- and out-degree $4$, and the graph is strongly connected. For odd $k$, $e \mapsto \mathrm{RC}(e)$ is a perfect matching of the edges into distinct pairs. An optimal sequence repeats no $k$-mer, so it is a path $F$, and $\mathrm{RC}$ of it is the reversed path $R$ through the complementary edges. Together they use every edge once, each taking exactly half.

## Sources

- Y. Orenstein, R. Shamir, "Design of shortest double-stranded DNA sequences covering all k-mers with applications to protein-binding microarrays and synthetic enhancers", *Bioinformatics* (2013), Section 3.2, Theorem 1, <https://doi.org/10.1093/bioinformatics/btt230> (PMC3694677).
