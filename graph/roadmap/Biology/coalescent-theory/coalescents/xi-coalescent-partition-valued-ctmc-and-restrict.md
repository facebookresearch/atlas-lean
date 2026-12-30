# The Ξ-coalescent rate matrix on partitions of a finite sample

Let $\Xi = a\,\delta_0 + \Xi_0$ be as in the definition of the [Ξ-merger rates](xi-coalescents-simultaneous-multiple-collisions.md) $\lambda_{b; k_1, \dots, k_r; s}$. For $n \ge 1$ define the matrix $Q^\Xi_n$ on the set $\mathcal P_n$ of
partitions of $\{1, \dots, n\}$: if $\pi$ has $b$ blocks and $\pi'$ is obtained from $\pi$ by merging $r \ge 1$ disjoint groups of $k_1, \dots, k_r \ge 2$ blocks, each
into one block, leaving $s = b - \sum_j k_j$ blocks unchanged, then $Q^\Xi_n(\pi, \pi') = \lambda_{b; k_1, \dots, k_r; s}$; all other off-diagonal entries are $0$, and the diagonal
makes the row sums $0$.

For a permutation $\sigma$ of the sample, let $\sigma\pi$ have blocks $\sigma(B)$ for $B \in \pi$.
For $\tau \in \mathcal P_{n+1}$ and $\rho \in \mathcal P_n$, the [restriction matrix](../partition-valued-kingman-coalescent/restrict-matrix.md)
has entry $R(\tau,\rho)=1$ if restricting $\tau$ to $\{1,\dots,n\}$ gives $\rho$, and $0$ otherwise. Then:

1. $Q^\Xi_n$ is a rate matrix (each off-diagonal entry is finite and nonnegative);
2. it is exchangeable, $Q^\Xi_n(\sigma\pi, \sigma\pi') = Q^\Xi_n(\pi, \pi')$ for every permutation $\sigma$ of $\{1, \dots, n\}$, because the rates depend only on the group sizes;
3. it is lumpable along the number of blocks, since the total rate from $\pi$ into partitions with a given number of blocks depends only on the number $b$ of blocks of $\pi$;
4. it is consistent under restriction, $Q^\Xi_{n+1} R = R\, Q^\Xi_n$ for the restriction map $R$ from $\mathcal P_{n+1}$ to $\mathcal P_n$, which is the consistency relation of the rates read on partitions.

When $\Xi$ is concentrated on $\{\zeta_2 = \zeta_3 = \dots = 0\}$, let $\Lambda$ be its image under $\zeta \mapsto \zeta_1$.
Then $Q^\Xi_n$ is the [Λ-coalescent rate matrix](rate-matrix.md) $Q^\Lambda_n$.

## Depends on

- [Merger rates of a coalescent with simultaneous multiple collisions](xi-coalescents-simultaneous-multiple-collisions.md), including finiteness, consistency and the Λ case
- [Set partitions of a labelled sample](../partition-valued-kingman-coalescent/sample-partition.md)
- [Families of disjoint groups of blocks](../../../Combinatorics/set-partitions/set-partitions-of-a-given-type/disjoint-families.md)
- [Rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Pull-back of a partition along a map](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/comap.md) for relabelling
- [Number of blocks of a sample partition](../partition-valued-kingman-coalescent/num-blocks.md)
- [Restriction matrix on sample partitions](../partition-valued-kingman-coalescent/restrict-matrix.md)
- [Definition of the Λ-coalescent rate matrix](rate-matrix.md)

## Proof depends on

- [Blocks of a partition pulled back along a bijection](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/parts-comap-equiv.md)
- [Pull-back along a bijection preserves the number of blocks](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/card-parts-comap-equiv.md)
- [Pull-back along a bijection and its inverse](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/comap-symm-comap.md)
- [Number of disjoint families with prescribed group sizes](../../../Combinatorics/set-partitions/set-partitions-of-a-given-type/card-disjoint-families-of-type-eq.md)
- [Blocks of a pulled-back partition](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/mem-comap-parts.md)
- [Merger of a single group of blocks](is-multi-merge.md)

## Related topics

- [The Λ-coalescent rate matrix on partitions of a finite sample](the-coalescent-rate-matrix-on-partitions-of-a-fi.md)

## Sources

- M. Birkner, J. Blath, M. Möhle, M. Steinrücken and J. Tams, "A modified lookdown construction for the Xi-Fleming-Viot process with mutation and populations with recurrent bottlenecks", arXiv:0808.0412 (2008), Sections 1.3–1.4; J. Schweinsberg, "Coalescents with simultaneous multiple collisions", Electronic Journal of Probability 5 (2000).
  - Birkner et al., arXiv:0808.0412v2, pp. 3–4, equations (1.1)–(1.3): merger rates and construction.
  - Schweinsberg, paper 12, Theorem 2 and Definition 3 (p. 6), discussion after Proposition 4 (pp. 6–7): finite restrictions, rates and the Λ case.
  - Schweinsberg, equation (18) and Proposition 12 (pp. 11–13), Lemma 18 and equation (23) (pp. 14–15), and the observation after Definition 19 (p. 16): finiteness, restriction and exchangeability.
  - Schweinsberg, equation (3) (p. 3) and Section 5.2, equations (69) and (71) (pp. 35–36): collision counts, rates by merger type and changes in the number of blocks.
