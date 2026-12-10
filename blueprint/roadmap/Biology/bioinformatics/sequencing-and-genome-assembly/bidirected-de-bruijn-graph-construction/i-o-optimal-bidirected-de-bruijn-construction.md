# I/O-optimal bidirected de Bruijn construction

This page is about building the bidirected de Bruijn graph of a set of DNA reads when the data do not fit in main memory. It asks how many disk block transfers (I/Os) the sort-based construction needs when it runs out of core.

A **bidirected graph** on vertex set $V$ has edges $(v_i, v_j, o_1, o_2)$ carrying an arrowhead orientation $o_1, o_2 \in \{\triangleleft, \triangleright\}$ at each endpoint. A walk is valid when, at every intermediate vertex, the arrowhead of the incoming edge matches that of the outgoing edge.

The reads are strings over $\Sigma = \{A, C, G, T\}$. The reverse complement of a string is the string reversed with $A \leftrightarrow T$, $C \leftrightarrow G$ exchanged. A $k$-mer is a substring of length $k$. Its **canonical** form is the lexicographically smaller of the $k$-mer and its reverse complement.

In the **bidirected de Bruijn graph of order $k$** ($k$ odd) built from the reads, each vertex is a pair (canonical $k$-mer, reverse complement). Two vertices are joined by an oriented edge exactly when the corresponding $k$-mers are adjacent, i.e. overlap by $k-1$ characters inside some $(k+1)$-mer of a read or of its reverse complement.

The **construction** enumerates all $(k+1)$-mers of the reads and of their reverse complements. It canonicalizes them, which turns each $(k+1)$-mer into one canonical oriented edge, and then radix-sorts them. Deduplication and vertex collection are linear scans of the sorted list.

$n$ is the total number of input characters, i.e. the sum of the read lengths. $M$ is the main memory size and $B$ is the disk block size, both in the same units as $n$. One I/O transfers one block between disk and main memory.

An external $R$-way merge sort sorts data on disk by repeatedly merging $R$ sorted runs into one. Here $R$ is this number of runs merged at a time.

**Theorem.** In the construction above, replacing the radix sort by an external $R$-way merge sort gives an out-of-core construction with an optimal $\Theta\!\left(\frac{n}{B}\,\frac{\log(n/B)}{\log(M/B)}\right)$ I/Os for main memory $M$ and block size $B$ (Kundeti et al. 2010, Theorem 3).

## Sources

- V. K. Kundeti, S. Rajasekaran, H. Dinh, M. Vaughn and V. Thapar, *Efficient parallel and out of core algorithms for constructing large bi-directed de Bruijn graphs*, BMC Bioinformatics 11 (2010), 560, Theorem 3. <https://doi.org/10.1186/1471-2105-11-560> (PMCID: PMC2996408)
