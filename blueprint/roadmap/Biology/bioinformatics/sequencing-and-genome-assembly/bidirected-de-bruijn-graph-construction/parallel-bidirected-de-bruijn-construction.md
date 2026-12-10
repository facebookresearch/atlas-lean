# Parallel bidirected de Bruijn construction

This page is about building the bidirected de Bruijn graph of a set of DNA reads on $p$ processors with the sort-based construction. It asks how long the parallel construction takes and how many messages the processors exchange.

A **bidirected graph** on vertex set $V$ has edges $(v_i, v_j, o_1, o_2)$ carrying an arrowhead orientation $o_1, o_2 \in \{\triangleleft, \triangleright\}$ at each endpoint. A walk is valid when, at every intermediate vertex, the arrowhead of the incoming edge matches that of the outgoing edge.

The reads $R$ are strings over $\Sigma = \{A, C, G, T\}$. $\overline{R}$ is the set of their reverse complements: each read is reversed and $A \leftrightarrow T$, $C \leftrightarrow G$ are exchanged. A $k$-mer is a substring of length $k$. Its **canonical** form is the lexicographically smaller of the $k$-mer and its reverse complement.

In the **bidirected de Bruijn graph of order $k$** ($k$ odd) built from reads $R$ over $\Sigma$, each vertex is a pair (canonical $k$-mer, reverse complement). Two vertices are joined by an oriented edge exactly when the corresponding $k$-mers are adjacent, i.e. overlap by $k-1$ characters inside some $(k+1)$-mer of a read or of its reverse complement.

The sequential construction enumerates all $(k+1)$-mers of $R \cup \overline{R}$. It canonicalizes them, which turns each $(k+1)$-mer into one canonical oriented edge between the canonical forms of its two $k$-mers. Then it radix-sorts these edges and removes duplicates.

In the parallel construction (Par-BiConstruct), the $N$ reads are distributed $N/p$ to each of $p$ processors. Each processor enumerates and canonicalizes the $(k+1)$-mers of its own reads. The sort is then a parallel radix/bucket (integer) sort that uses no all-to-all communication.

The number of **messages** is the total number of messages (i.e. $k$-mers) that all processors communicate during the whole algorithm. $n$ is the total number of input characters.

**Theorem.** Let $n$ be the total number of input characters. With $p$ processors the construction runs in $O(n/p)$ time with $O(n)$ messages (Kundeti et al. 2010, Theorem 2).

## Sources

- V. K. Kundeti, S. Rajasekaran, H. Dinh, M. Vaughn and V. Thapar, *Efficient parallel and out of core algorithms for constructing large bi-directed de Bruijn graphs*, BMC Bioinformatics 11 (2010), 560, Theorem 2. <https://doi.org/10.1186/1471-2105-11-560> (PMCID: PMC2996408)
