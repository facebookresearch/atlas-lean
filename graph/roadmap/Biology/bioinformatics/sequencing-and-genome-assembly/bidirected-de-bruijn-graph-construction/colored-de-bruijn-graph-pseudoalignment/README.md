# Colored de Bruijn graph pseudoalignment

Pseudoalignment compares a query with reference sequences using the colors of its $k$-mers rather than a base-by-base alignment. The [hybrid method](../../hybrid-pseudoalignment-and-key-k-mers/hybrid-reports.md) counts only query $k$-mers found in the database. The graph lets us recover every node's colors from those of a [key $k$-mer](../../hybrid-pseudoalignment-and-key-k-mers/exists-mem-key-kmers-color-set-eq.md).

## The colored graph

Let $k$ be a natural number and $D$ a list of sequences, each labelled by a color. Assume decidable equality on letters and colors. The [nodes](../../hybrid-pseudoalignment-and-key-k-mers/nodes.md) are the distinct [$k$-mers](../../de-bruijn-graph-genome-assembly/kmers.md) of $D$: a word is a node [exactly when it occurs as a length-$k$ window](../../hybrid-pseudoalignment-and-key-k-mers/mem-nodes.md) in some sequence of $D$. For two nodes $u$ and $v$ of the [node-centric de Bruijn graph](../../de-bruijn-graph-genome-assembly/de-bruijn-graph.md), there is an edge $u \to v$ exactly when deleting the first letter of $u$ and the last letter of $v$ gives the same word. For $k=0$ both deletions leave the empty word unchanged.

The [color set](../../hybrid-pseudoalignment-and-key-k-mers/color-set.md) $S(x)$ [contains $i$](../../hybrid-pseudoalignment-and-key-k-mers/mem-color-set.md) exactly when a sequence of color $i$ has $x$ among its $k$-mers. It is [nonempty exactly for nodes](../../hybrid-pseudoalignment-and-key-k-mers/color-set-nonempty-iff.md). For each reference $R_i$ among $R_1,\ldots,R_n$, [include both $R_i$ and its reverse complement with color $i$](../../hybrid-pseudoalignment-and-key-k-mers/reference-database.md). If the [reverse complement](../rc.md) uses an involutive letter complement, [$i \in S(x)$ exactly when $x$ or its reverse complement is a $k$-mer of $R_i$](../../hybrid-pseudoalignment-and-key-k-mers/mem-color-set-reference-database.md).

## Three reporting rules

For a query $Q$, let $L$ list its $k$-mers in order, including repetitions. Let [$K(Q)$](../../hybrid-pseudoalignment-and-key-k-mers/found-kmers.md) retain just the entries with nonempty color sets. The [hit count](../../hybrid-pseudoalignment-and-key-k-mers/hit-count.md) for color $i$ on a list $A$ counts entries $x$ with $i \in S(x)$. The [presence rule](../../hybrid-pseudoalignment-and-key-k-mers/presence-at-least.md) requires this count to be at least $\tau |A|$, where $\tau$ is the threshold. This comparison takes place in a semiring with a relation $\le$, typically the real numbers with $\tau \in [0,1]$.

- The [threshold method](../../hybrid-pseudoalignment-and-key-k-mers/threshold-reports.md) applies the presence rule to $L$.
- The hybrid method applies the same rule to $K(Q)$. Using $L$ instead gives the threshold method.
- The [intersection method](../../hybrid-pseudoalignment-and-key-k-mers/intersection-reports.md) reports the [intersection of the color sets](../../hybrid-pseudoalignment-and-key-k-mers/set-of-intersection-reports.md) over $K(Q)$. If $K(Q)$ is empty, it reports every color.

Passing from $L$ to $K(Q)$ [preserves each hit count](../../hybrid-pseudoalignment-and-key-k-mers/hit-count-found-kmers.md). If every query $k$-mer is a node, [threshold and hybrid agree](../../hybrid-pseudoalignment-and-key-k-mers/threshold-reports-iff-hybrid-reports.md). In a linearly ordered field, the hybrid method [includes every color reported by the threshold method](../../hybrid-pseudoalignment-and-key-k-mers/of-threshold-reports.md) for $\tau \ge 0$ and [agrees with the intersection method](../../hybrid-pseudoalignment-and-key-k-mers/hybrid-reports-one-iff.md) at $\tau=1$.

## Key $k$-mers and forward walks

A word $v$ is a [key $k$-mer](../../hybrid-pseudoalignment-and-key-k-mers/is-key-kmer.md) if any of the following holds:

- An out-neighbor of $v$ is the [first $k$-mer](../../hybrid-pseudoalignment-and-key-k-mers/is-first-kmer.md) of a sequence in $D$.
- $v$ is the [last $k$-mer](../../hybrid-pseudoalignment-and-key-k-mers/is-last-kmer.md) of a sequence in $D$.
- An out-neighbor of $v$ has in-degree at least two.
- $v$ has out-degree at least two.

[Every key $k$-mer is a node](../../hybrid-pseudoalignment-and-key-k-mers/mem-nodes-2.md). The [set of key nodes](../../hybrid-pseudoalignment-and-key-k-mers/key-kmers.md) contains [exactly the words satisfying at least one of these conditions](../../hybrid-pseudoalignment-and-key-k-mers/mem-key-kmers.md). A non-key node $v$ has [out-degree one](../../hybrid-pseudoalignment-and-key-k-mers/out-deg-eq-one-of-not-is-key-kmer.md), and [its unique out-neighbor $u$ satisfies $S(v)=S(u)$](../../hybrid-pseudoalignment-and-key-k-mers/exists-unique-adj-and-color-set-eq.md).

A [forward walk to a key $k$-mer](../../hybrid-pseudoalignment-and-key-k-mers/is-walk-to-key.md) stops at the first key node, possibly its starting node. From each node such a walk [exists](../../hybrid-pseudoalignment-and-key-k-mers/exists-is-walk-to-key.md) and [is unique](../../hybrid-pseudoalignment-and-key-k-mers/eq-of-head-eq.md). Its [endpoints have the same color set](../../hybrid-pseudoalignment-and-key-k-mers/color-set-eq.md). The [distinct color sets of the key nodes](../../hybrid-pseudoalignment-and-key-k-mers/image-color-set-key-kmers.md) are exactly those of all nodes.

## Remarks

The source's claims beyond the statement above.

Alanko et al. attribute robustness to sequencing errors, adapters and database gaps to ignoring absent $k$-mers, and tolerance of genuine variation to the choice of threshold (Section 3.2) (not read; unverified). They also describe storing a color-set pointer at every $d$-th node of the forward walks, for a positive integer $d$, to limit a lookup to at most $d$ steps (Section 3.3) (not read; unverified).

## Sources

- J. N. Alanko, J. Vuohtoniemi, T. Mäklin, S. J. Puglisi, "Themisto: a scalable colored k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes", *Bioinformatics* (2023), Section 2 (notation), Section 3.1 (threshold and intersection methods), Section 3.2 (hybrid method) and Section 3.3 (key $k$-mers and Lemma 1 with proof), <https://doi.org/10.1093/bioinformatics/btad233> (PMC10311346).
