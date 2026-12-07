# Expected number of false-positive junctions

This page concerns the first pass of a two-pass algorithm that finds the junctions of a de Bruijn graph with a Bloom filter. It asks how many non-junction vertices that first pass is expected to leave wrongly marked as candidate junctions.

**Setting.** For a string $s$ and integer $k$, the de Bruijn graph $G(s,k)$ has the $k$-mers of $s$ as vertices and an edge $u\to v$ whenever some $(k+1)$-mer of $s$ has prefix $u$ and suffix $v$; for a collection $S=\{s_1,\dots,s_n\}$ of complete genomes, $G(S,k)=\bigcup_iG(s_i,k)$. A vertex is a *bifurcation* if it has more than one incoming or more than one outgoing edge, a *sentinel* if it is the first or last $k$-mer of an input string, and a *junction* if it is either.

**Two-pass algorithm and false junctions.** A first pass inserts all $(k+1)$-mers of $S$ into a Bloom filter with $b$ bits and $h$ hash functions and marks a position as a candidate junction if the filter reports more than one in- or out-neighbour; a second pass removes false candidates with an exact hash table. A *false-positive junction* is a non-junction vertex whose positions are still marked at the end of the first pass, and $\mathrm{FP}$ is the number of false-positive junctions. Here $\mathbb E$ denotes expectation, $e$ is Euler's number, and $q$ is the probability that a single query to the Bloom filter returns a false positive.

**Proposition.** If the graph has $E$ edges and $L$ non-junction vertices, the expected number of false-positive junctions after the first pass is $\mathbb E[\mathrm{FP}]=L\Big(1-(1-q)^6\Big)$, where $q=\big(1-e^{-hE/b}\big)^h$, assuming independent queries, since each non-junction vertex has one true in-edge and one true out-edge and three possible false edges on each side.

## Expansion

Detecting junctions needs only neighbourhood queries, which a Bloom filter answers with one-sided error: true junctions are never missed, and false positives are filtered in the second pass, whose memory is proportional to the surviving candidates rather than to all $k$-mers.

## Depends on

- [The k-mers of a string](../kmers.md)
- [Exponential approximation of the Bloom filter false-positive rate](../../../../../ComputerScience/data-structures/hashing/bloom-filter/exp-approx.md)

## Proof depends on

None.

## Sources

- Ilia Minkin, Son Pham, Paul Medvedev, "TwoPaCo: An efficient algorithm to build the compacted de Bruijn graph from many complete genomes", arXiv:1602.05856: Section 7 (theoretical analysis of false-positive junctions). <https://doi.org/10.48550/arXiv.1602.05856>
