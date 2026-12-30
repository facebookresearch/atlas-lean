# k-mer mapability maps

Consider a finite indexed collection of genome strings over an alphabet with decidable equality. The mapability of a sequence counts the positions where a window of the same length differs from the sequence in at most the allowed number of letters. Overlapping matches count separately.

- **Mapability.** Compare [exact occurrences](../mem-exact-occurrences.md) with [occurrences allowing mismatches](../mem-mismatch-occurrences.md). See the [Hamming ball](../mem-hamming-ball.md), the [sum over that ball](../mapability-eq-sum-exact-mapability.md) and the [zero-tolerance case](../mapability-zero.md).
- **$k$-mapability map.** See the [length of the map](../length-mapability-map.md) and the [entry at each starting position](../get-elem-mapability-map.md).
- **Monotonicity.** See [passing to a substring](../exact-mapability-le-of-substring.md), the [equality case for a unique occurrence](../exact-mapability-eq-iff-contained.md) and [increasing the mismatch tolerance](../mapability-mono.md).

Suppose a contig ends in a prefix of a read. By the [unambiguous extension criterion](../unambiguous-extension-iff.md), every exact match of the prefix extends to the read at the same position on the same string if and only if the prefix and the read have equal exact counts. The prefix need not be unique in the read. For copies of the prefix that do not continue as the read, see the [extension surplus](../extension-surplus.md).

## Remarks

The source's claims beyond the statement above.

Du et al. report that in whole-genome sequencing, surplus copies of the overlap generate misleading reads that match the overlap but continue differently. They say the expected number of these reads scales with both the surplus and the read-count distribution for a region as long as the overlap. Under uniform sampling they model those counts as Poisson. They also describe using precomputed mapability maps to predict assembly behaviour and choose the least costly combination of short-, medium- and long-read coverage for a target accuracy in reconstructing large novel insertions (Materials and Methods, “The mapability data” and “Simulation of same/similar/misleading-reads in de novo reconstruction”) (not read; unverified).

## Sources

- J. Du, R. D. Bjornson, Z. D. Zhang, Y. Kong, M. Snyder, M. B. Gerstein, "Integrating sequencing technologies in personal genomics: optimal low cost reconstruction of structural variants", PLoS Computational Biology 5 (2009) e1000432, Materials and Methods, Definitions 1–2 and Lemmas 1–2, sections "The mapability data" and "Simulation of same/similar/misleading-reads in de novo reconstruction", <https://doi.org/10.1371/journal.pcbi.1000432> (PMC2700963).
