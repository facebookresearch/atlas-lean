# Linear-time bidirected de Bruijn construction

This page is about the sequential cost of building the bidirected de Bruijn graph of a set of DNA reads. The method enumerates, canonicalizes and radix-sorts the $(k+1)$-mers of the reads and their reverse complements. The question is how its running time grows with the size of the input.

A **bidirected graph** on vertex set $V$ has edges $(v_i, v_j, o_1, o_2)$ carrying an arrowhead orientation $o_1, o_2 \in \{\triangleleft, \triangleright\}$ at each endpoint. A walk is valid when, at every intermediate vertex, the arrowhead of the incoming edge matches that of the outgoing edge.

The reads $R$ are strings over $\Sigma = \{A, C, G, T\}$, so the alphabet size is $|\Sigma| = 4$. $\overline{R}$ is the set of reverse complements of the reads: each read is reversed and $A \leftrightarrow T$, $C \leftrightarrow G$ are exchanged. A $k$-mer is a substring of length $k$. The **canonical** form of a $k$-mer is the lexicographically smaller of the $k$-mer and its reverse complement.

In the **bidirected de Bruijn graph of order $k$** ($k$ odd) built from reads $R$ over $\Sigma$, each vertex is a pair (canonical $k$-mer, reverse complement). Two vertices are joined by an oriented edge exactly when the corresponding $k$-mers are adjacent, i.e. overlap by $k-1$ characters inside some $(k+1)$-mer of a read or of its reverse complement.

Canonicalizing a $(k+1)$-mer $z$ replaces its two $k$-mers $z[1..k]$ and $z[2..k+1]$ by their canonical forms. It also records at each endpoint whether that $k$-mer was canonical, which fixes the arrowheads, so the result is one canonical oriented edge. Radix-sorting these edges groups duplicates together. $N$ is the number of reads.

**Theorem.** Let $n$ be the total number of input characters. Enumerating all $(k+1)$-mers of $R \cup \overline{R}$, canonicalizing them and radix-sorting them builds the bidirected de Bruijn graph in $\Theta(n)$ time, provided $k \log|\Sigma| = O(\log N)$ for $N$ reads (Kundeti et al. 2010, Theorem 1).

## Expansion

With reads of length $r$ there are $(r-k)N$ candidate $(k+1)$-mers. There are $O(n)$ keys of $(k+1)\log_2|\Sigma| = O(\log N)$ bits each.

Radix sorting them with digits of $\Theta(\log N)$ bits makes each pass a counting sort into $O(N)$ buckets. Each pass costs $O(n+N) = O(n)$ since $N \le n$, and $O(k\log|\Sigma|/\log N) = O(1)$ passes suffice, so sorting takes $\Theta(n)$. With constant-width digits, as in the source's proof, the cost $\Theta(kn\log|\Sigma|)$ is only $O(n\log N)$.

All other steps (deduplication, orientation assignment from canonical forms) are linear scans of the sorted list, so sorting dominates. Because edges are generated only from $(k+1)$-mers actually present in reads, no spurious edges between $k$-mers that never co-occur arise.

## Sources

- V. K. Kundeti, S. Rajasekaran, H. Dinh, M. Vaughn and V. Thapar, *Efficient parallel and out of core algorithms for constructing large bi-directed de Bruijn graphs*, BMC Bioinformatics 11 (2010), 560, Theorem 1. <https://doi.org/10.1186/1471-2105-11-560> (PMCID: PMC2996408)
