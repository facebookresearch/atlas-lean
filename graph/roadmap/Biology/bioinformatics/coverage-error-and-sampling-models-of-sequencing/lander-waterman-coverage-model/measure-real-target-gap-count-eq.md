# Gap census for a target genome

Let `0 < a < 1` be the read length as a fraction of the
target genome, `p` the target abundance and $K = \min(N, \lfloor 1/a \rfloor)$. The number $G$
of gaps in the target (`targetGapCount`) satisfies, for every `g`,

$$P(G = g) = \sum_{k = g}^{K} (-1)^{k - g} \binom{k}{g} \binom{N}{k}\, p^k (1 - k a)^{k - 1}
  (1 - p k a)^{N - k},$$

where for `k = 0` the factor $(1 - k a)^{k - 1}$ is `1`; for `g = 0` the event includes the
samples with no target read.

## Sources

- M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67 (2013) 1141–1161, Section 2.1, Theorem 1 (with $\binom{R}{k}\binom{R-k}{\beta-k} = \binom{R}{\beta}\binom{\beta}{k}$), proved in Section 4.1 by conditioning Stevens' theorem on the number of target reads.
