# Compacted de Bruijn graph and unitigs

Let $K$ be a finite set of words over an alphabet with a linear order. In the node-centric de Bruijn graph of $K$, the vertices are the elements of $K$, and $u \to v$ is an edge when $u$ without its first letter equals $v$ without its last letter (for $k$-mers, the length-$(k-1)$ suffix of $u$ is the length-$(k-1)$ prefix of $v$), self-loops included. A *non-branching path* is a nonempty list $v_1, \dots, v_\ell$ of pairwise distinct elements of $K$ such that, for $1 \le i < \ell$, $v_i \to v_{i+1}$ is an edge, $v_i$ has out-degree $1$ and $v_{i+1}$ has in-degree $1$. A *unitig* is a non-branching path that no element of $K$ extends at either end, so that adding an element at its front or at its end gives no non-branching path; it is *circular* when its last element $v$ and its first element $u$ also form an edge $v \to u$ with $v$ of out-degree $1$ and $u$ of in-degree $1$.

The **vertices of the compacted de Bruijn graph** of $K$ are its unitigs that are not circular, together with the circular unitigs whose first element is their least in the lexicographic order of words, so that each circular unitig is taken once.

## Remarks

The edges of the compacted de Bruijn graph join a vertex $P$ to a vertex $Q$ when the last element of $P$ and the first element of $Q$ form an edge of the de Bruijn graph: for $k$-mers, a $(k-1)$-overlap between the end of $P$ and the start of $Q$.

The unitigs partition $K$ up to rotation, compaction keeps the walks and the spelled strings, and the compacted graph has at most $|K|$ vertices: see [Compacted de Bruijn graph: unitigs partition the `k`-mers up to rotation, walks are kept](compacted-de-bruijn-properties.md).

**The source's claims beyond the statement above.**

Chikhi, Limasset and Medvedev work over the alphabet $\{A, C, G, T\}$ (Section 3), and extend their algorithm to the bidirected de Bruijn graph, in which a $k$-mer and its reverse complement are identified, to handle the double-stranded nature of DNA (Section 6). Their tool BCALM 2 computes the compacted graph directly from the $k$-mers of a read set in low memory by distributing $k$-mers into buckets by minimizers, compacting within buckets in parallel, and gluing unitig fragments across buckets (Section 1).

## Sources

- R. Chikhi, A. Limasset, P. Medvedev, "Compacting de Bruijn graphs from sequencing data quickly and in low memory", Bioinformatics 32(12) (2016) i201–i208, <https://doi.org/10.1093/bioinformatics/btw279> (PMC4908363).
- P. A. Pevzner, H. Tang, M. S. Waterman, "An Eulerian path approach to DNA fragment assembly", Proc. Natl. Acad. Sci. USA 98 (2001) 9748–9753.
