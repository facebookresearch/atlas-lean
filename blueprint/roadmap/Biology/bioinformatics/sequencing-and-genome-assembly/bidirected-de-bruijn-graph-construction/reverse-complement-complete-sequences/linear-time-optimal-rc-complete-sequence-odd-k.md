# Linear-time optimal RC complete sequence, odd k

For odd $k$, this page asks how to build an RC complete sequence of minimum length, and how fast, by a variant of the Euler-tour algorithm run on the de Bruijn graph of order $k-1$.

Work over the DNA alphabet $\{A,C,G,T\}$ with complement $A \leftrightarrow T$, $C \leftrightarrow G$; $\mathrm{RC}(s)$ is $s$ reversed and complemented. Measure the length of a sequence by its number of $k$-mers (a sequence of length $t$ has $t + k - 1$ letters). A sequence $s$ is *RC complete of order $k$* if for every $k$-mer $x$ at least one of $x$, $\mathrm{RC}(x)$ occurs in $s$. For odd $k$ every RC complete sequence of order $k$ has length at least $4^k/2$ ([Length lower bound for RC complete sequences](length-lower-bound-for-rc-complete-sequences.md)).

The *de Bruijn graph of order $k-1$* has the $4^{k-1}$ sequences of $k-1$ letters as vertices and, for each $k$-mer $x$, one edge from the first $k-1$ letters of $x$ to the last $k-1$ letters of $x$; its *size* is its number of vertices plus its number of edges. For an edge $e$, $\mathrm{RC}(e)$ is the edge of the $k$-mer $\mathrm{RC}(e)$. The *forward path* is the path the traversal extends at its end; the *reverse path* is extended at its start by the reverse complements of the forward edges, so it runs through the complementary edges in reverse order. An *Euler-tour traversal* walks along unmarked edges, marking each edge it uses, restarts from a visited vertex that still has unmarked outgoing edges when it reaches a dead end, and splices the closed cycles into one.

**Theorem.** Let $k$ be odd. An Euler-tour traversal of the de Bruijn graph of order $k-1$ that, whenever it appends an edge $e$ to the forward path, prepends $\mathrm{RC}(e)$ to a reverse path and marks both, outputs two edge-disjoint paths without repeated edges, one the reverse complement of the other, that together cover all edges of the graph. It runs in time linear in the size of the graph, so the bound $4^k/2$ is attained.

## Depends on

- [De Bruijn multigraph of a string](../../de-bruijn-graph-genome-assembly/de-bruijn-edges.md)
- [Length lower bound for RC complete sequences](length-lower-bound-for-rc-complete-sequences.md)

## Proof depends on

- [De Bruijn multigraph of a string](../../de-bruijn-graph-genome-assembly/de-bruijn-edges.md)
- [Length lower bound for RC complete sequences](length-lower-bound-for-rc-complete-sequences.md)
- [Odd-k optimality via reverse-complementary paths](odd-k-optimality-via-reverse-complementary-paths.md)

## Expansion

In the de Bruijn graph of order $k-1$ each $k$-mer is an edge, every vertex has in- and out-degree $4$, and the graph is strongly connected. In the construction, if the forward walk reaches a dead end then so does the reverse one, and both close cycles. The cycles can be spliced as in Hierholzer's algorithm, and strong connectivity forces the forward and reverse cycle sets to cover a single component together.

## Sources

- Y. Orenstein, R. Shamir, "Design of shortest double-stranded DNA sequences covering all k-mers with applications to protein-binding microarrays and synthetic enhancers", *Bioinformatics* (2013), Section 3.2, Theorem 2, <https://doi.org/10.1093/bioinformatics/btt230> (PMC3694677).
