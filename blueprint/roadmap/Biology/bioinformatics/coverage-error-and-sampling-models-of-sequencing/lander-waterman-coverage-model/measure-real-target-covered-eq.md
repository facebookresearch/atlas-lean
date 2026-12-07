# Complete coverage of the target

For `0 < a < 1`, the probability that the target receives
at least one read and is completely covered by its reads is

$$1 - (1 - p)^N - \sum_{g = 1}^{N} P(G = g).$$

This is derived from Corollary 1 of the source, which takes complete coverage to be the event
$G = 0$, of probability $1 - \sum_{g = 1}^{N} P(G = g)$, and corrects it by subtracting
$(1 - p)^N$: the event $G = 0$ also holds the samples with no target read, of probability
$(1 - p)^N$, which have no gap although no part of the target is covered.

## Sources

- M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67 (2013) 1141–1161, Section 2.2, Corollary 1 (complete coverage as `B = 0`), corrected by the probability of the samples with no target read.
