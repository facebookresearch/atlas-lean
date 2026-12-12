# Intron clusters from shared splice junctions

Fix a type of splice sites with decidable equality and a finite set $\mathcal{I}$ of introns,
each an ordered pair $(a, b)$ of sites with donor end $a$ and acceptor end $b$. Fix finitely
many samples, read counts $y_{ij} \in \mathbb{N}$ for each sample $i$ and intron $j$, a minimum
read count $m \in \mathbb{N}$ (default $30$) and a minimum fraction $f$, a nonnegative rational
(default $1/1000$, that is $0.1\%$). Write $Y_j = \sum_i y_{ij}$ for the count of intron $j$
pooled over the samples.

For a finite set $S$ of introns, the **junction-sharing graph** on $S$ has vertex set $S$ and an
edge between two distinct introns $(a, b)$ and $(a', b')$ exactly when they share a splice
junction: $a = a'$ or $b = b'$. A donor equal to another intron's acceptor gives no edge. The
**clusters** of $S$ are the vertex sets of the connected components of this graph with at least
two vertices; an intron with no neighbour lies in no cluster.

**Filtering.** One round sends $S$ to a set $F(S)$. In each cluster $B$ of $S$, keep the introns
$j \in B$ with

$$Y_j \ge m \quad\text{and}\quad Y_j \ge f \sum_{k \in B} Y_k,$$

where the cluster total is taken before any deletion: an intron below either threshold is
removed, and equality keeps it. Then $F(S)$ is the union of the clusters of the set of kept
introns, so an intron left without a neighbour is dropped as well. Starting from
$S_0 = \mathcal{I}$, apply rounds, stopping at the first round that leaves the set unchanged and
in any case after $\lvert\mathcal{I}\rvert$ rounds; call the result $S^\ast$. The **intron
clusters** of the data are the clusters of $S^\ast$, each a set of introns. When no two introns
of $\mathcal{I}$ share a junction there are none. No overlap or strand condition is imposed;
in the source, $\mathcal{I}$ is one group of overlapping introns.

## Remarks

The source's claims beyond the statement above. The introns come from RNA-seq split reads:
"split-reads that map with minimum 6nt into each exon are extracted from aligned .bam files.
Overlapping introns defined by split-reads are then grouped together" (Online Methods,
"Identifying alternatively excised introns"). For each final cluster $C$ and sample $i$, the
vector of intron counts $(y_{ij})_{j \in C}$, its total $n_{iC} = \sum_{j \in C} y_{ij}$ and the
excision proportions $y_{ij}/n_{iC}$, defined only when $n_{iC} > 0$, are stated on
[Intron clusters and their quantification from split reads](intron-clusters-from-split-reads.md);
see also [Proportions eq none iff](proportions-eq-none-iff.md) and
[Sum proportions](sum-proportions.md).

## Expansion

Two introns sharing a donor (or an acceptor) are mutually exclusive uses of that splice site. This exclusivity does not extend through a whole component: the introns $(1, 3)$, $(1, 7)$ and $(5, 7)$ form one cluster, yet $(1, 3)$ and $(5, 7)$ are disjoint and can both be spliced out of one transcript. The proportions $y_{ij}/n_{iC}$ are therefore shares of the observed junction counts in the cluster, not probabilities of mutually exclusive choices made by each molecule; they are comparable across samples without reference to annotated transcripts. Connected components are unique and are found in linear time by breadth-first search. Removing a low-count intron can disconnect a component (when that intron was the only link between two groups of introns), which is why the procedure re-clusters after each filtering pass; since every pass removes at least one intron or stops, the iteration terminates after at most $\lvert\mathcal{I}\rvert$ passes.

## Related topics

- [Filter Round subset](filter-round-subset.md) proves that a filtering round only deletes
  introns.
- [Filter Round stabilises](filter-round-stabilises.md) proves that the sets of the rounds are
  constant from some round $n \le \lvert\mathcal{I}\rvert$ on.
- [Filter Round filter Introns](filter-round-filter-introns.md) proves that one more round
  leaves $S^\ast$ unchanged.

## Sources

- Y. I. Li, D. A. Knowles, J. Humphrey, A. N. Barbeira, S. P. Dickinson, H. K. Im and J. K. Pritchard, "Annotation-free quantification of RNA splicing using LeafCutter", *Nature Genetics* 50 (2018), 151–158, Figure 1 and Online Methods "Identifying alternatively excised introns", <https://doi.org/10.1038/s41588-017-0004-9> (PMC5742080).
