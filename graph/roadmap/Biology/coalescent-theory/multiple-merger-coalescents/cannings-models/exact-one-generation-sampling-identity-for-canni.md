# One-generation sampling identity for Cannings partitions

In a [Cannings model](cannings-model.md) with population size $N$ and offspring vector $\nu = (\nu_1, \dots, \nu_N)$, sample $b \le N$ distinct children of one generation and let $\pi$ be the partition of $[b]$ by common parent, with blocks $B_1, \dots, B_a$ (singletons included). Then

$$P_N(\pi) = \frac{(N)_a}{(N)_b}\, \mathbb{E}\Bigl[\prod_{j=1}^{a} (\nu_j)_{|B_j|}\Bigr],$$

where $(x)_k = x(x - 1) \cdots (x - k + 1)$ is the falling factorial. The proof sums over ordered tuples of distinct parents, whose terms are equal by the exchangeability of parents, and uses the exchangeability of children for the sample.

In particular, the probability that two sampled children share a parent is $P_N(\{1, 2\}) = \mathbb{E}[(\nu_1)_2]/(N - 1) = c_N$, and $\sum_{\pi} P_N(\pi) = 1$ over the partitions of $[b]$.

## Depends on


- [Cannings model](cannings-model.md)
- [Offspring numbers of a parent map](offspring.md)
- [Probability of an event for the parents of a sample](sample-prob.md)
- [Expectation under a Cannings model](expect.md)
- [Coalescence probability of a Cannings model](coal-prob.md)

## Expansion

1. For $N\ge 3$, analyze the sweepstake law in which all children share one uniformly chosen parent with probability $c_N$, and otherwise the child-to-parent map is a uniformly chosen bijection. Show that the partition with blocks $\{1,2\}$ and $\{3\}$ has probability $0$, and that the partition with the sole block $\{1,2,3\}$ has probability $c_N$.
2. For a sample of three distinct children in a Cannings model with $N\ge 3$, check explicitly that the five partition probabilities sum to $1$: the all-singleton partition, the three partitions with one pair and one singleton, and the one-block partition.

## Proof depends on

- [Sampling probability for a specified tuple of parents](specified-parent-tuple-prob.md)
- [Exchangeability of samples](sum-law-comp-emb.md)
- [Exchangeable offspring numbers](expect-offspring-comp-perm.md)
- [Merger probabilities are offspring factorial moments](../coalescent-limits-of-cannings-models/merge-prob-mul-desc-factorial.md)
- [The probabilities of the parent maps sum to one](sum-to-real-law.md)

## Sources

- M. Möhle and S. Sagitov, A classification of coalescent processes for haploid exchangeable population models, *Ann. Probab.* 29 (2001), 1547–1562, <https://doi.org/10.1214/aop/1015345761> (sampling identities).
