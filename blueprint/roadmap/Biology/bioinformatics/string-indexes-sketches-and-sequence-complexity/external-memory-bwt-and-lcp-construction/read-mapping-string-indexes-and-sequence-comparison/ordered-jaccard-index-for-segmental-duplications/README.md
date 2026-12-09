# Ordered Jaccard index for segmental duplications

Detecting segmental duplications (long, low-copy paralogous repeats) from k-mer similarity, using a colinear version of the Jaccard index that coincides with the classical one under the standard duplication-then-mutation error model and is computable by a linear scan.

- [Ordered Jaccard index equals the k-mer Jaccard index for paralogs](ordered-jaccard-index-equals-the-k-mer-jaccard-index-for-paralogs.md)
- [Single-letter mutation event](point-edit.md)
- [Applying a point edit](apply.md)
- [Position map of a point edit](track.md)
- [A point edit moves letters along its position map](get-elem-apply-of-track.md)
- [A point edit keeps positions in order](track-lt-track.md)
- [Applying a mutation history](apply-all.md)
- [Descendant position under a mutation history](trace.md)
- [A mutation history keeps surviving ancestral positions in order](trace-lt-trace.md)
- [k-mer set of a string](kmer-set.md)
- [Size of a maximum colinear k-mer matching](ordered-kmer-match.md)
- [Ordered k-mer Jaccard index](ordered-kmer-jaccard.md)
- [Shared k-mers are unmutated ancestral copies](shared-kmers-unmutated.md)
- [Shared k-mers of paralogs are matched colinearly](is-colinear-match-pairs-kmers.md)
- [The maximum colinear k-mer matching of paralogs counts their shared k-mers](ordered-kmer-match-eq-card-inter.md)
- [Ordered Jaccard index equals the k-mer Jaccard index for paralogs](ordered-kmer-jaccard-eq-jaccard-index.md)
- [A linear scan computes the colinear k-mer matching of paralogs](scan-kmers-eq-ordered-kmer-match.md)
