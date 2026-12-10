# Unambiguous read-extension criterion

This page considers overlap-based assembly of a target genome. It asks when extending a contig with an overlapping read is guaranteed to be unambiguous. It also asks what the difference between the occurrence counts of the overlap and of the read counts when the extension is not guaranteed.

**Setting.** Let $G$ be a target genome (a string, or a set of strings). A *read* is a sequenced fragment of the genome, and a *contig* is a sequence assembled from overlapping reads. For a sequence $t$, the mapability $M(t, G)$ of $t$ in $G$ with no mismatches is the number of exact occurrences of $t$ in $G$.

**Theorem.** In overlap-based assembly of a target genome $G$, let a contig end in a sequence $s$ that overlaps a read $r$ (so $s$ is a prefix of $r$), with $s$ occurring exactly once in $r$. By [Mapability is monotone under taking substrings](mapability-is-monotone-under-taking-substrings.md), extending the contig with $r$ is guaranteed unambiguous iff $M(s, G) = M(r, G)$, i.e. $s$ never occurs in $G$ outside $r$. When $M(s, G) > M(r, G)$, the surplus $M(s, G) - M(r, G)$ counts genomic copies of $s$ that do not continue as $r$.

## Expansion

Remark (simulation in Du et al.). In a whole-genome experiment the copies of $s$ that do not continue as $r$ generate *misleading reads*: reads that share the overlap but extend into a different sequence. The simulation of Du et al. generates such reads based on the surplus $M(s, G) - M(r, G)$ and on the distribution of the number of reads covering a region of that length, taken empirically or as a Poisson distribution for uniform sampling. This lets a simulator predict assembly behaviour without generating reads genome-wide. Precomputing mapability maps of a target region for a range of $k$ (read lengths) and mismatch levels gives, for any overlap, the number of competing genomic copies. A simulated assembler then either extends correctly, follows an over-represented misleading extension, or stops at the longest extension common to all supporting reads. A paired-end read whose mate $r'$ maps uniquely in the reference ($M(r', G) = 1$) anchors the extension. The resulting reconstruction rates for large novel insertions guide the choice of long-, medium- and short-read coverages that minimizes cost at a target accuracy.

## Sources

- J. Du, R. D. Bjornson, Z. D. Zhang, Y. Kong, M. Snyder, M. B. Gerstein, "Integrating sequencing technologies in personal genomics: optimal low cost reconstruction of structural variants", PLoS Computational Biology 5 (2009) e1000432, Materials and Methods, section "Simulation of same/similar/misleading-reads in de novo reconstruction", <https://doi.org/10.1371/journal.pcbi.1000432> (PMC2700963).
