# Neutral Moran genealogy as a relabeled Cannings model

Fix an integer $N\ge2$. Label the individuals $0,\ldots,N-1$.
In each **neutral** Moran step choose a uniform
reproducer $R$ and, independently, a uniform replaced individual $J$.
Allow $R=J$. The parent map is $f(J)=R$ and $f(i)=i$ for $i\ne J$.
Take independent choices at successive steps.
This literal map law is not child-permutation invariant: the identity
has mass $1/N$, while any nonidentity permutation, in particular a
transposition, has mass zero.

Let $\sigma,\tau$ be independent uniform permutations of child and
parent labels, independent of $f$, and replace it by
$\widetilde f=\tau\circ f\circ\sigma$ independently at each step.
This law is invariant under either permutation action and defines a
Cannings model. Its unlabelled ancestral partition process has exactly
the same law as the literal neutral Moran process, for a fixed sample
of $n$ distinct individuals, $0\le n\le N$. At each step back in time,
two sample members lie in the same block exactly when their ancestors
have the same label. The equality in law concerns sample partitions, not
individual-label trajectories.

For either encoding let $\nu_j$ be the number of children of parent $j$.
For $k=2,3$ let $\mu_k$ be the average over parents of the expected
falling factorial $\nu_j(\nu_j-1)\cdots(\nu_j-k+1)$. Let $c_N$ be the
probability that two specified distinct children share a parent. Then

$$\mu_2=\frac{2(N-1)}{N^2},\qquad\mu_3=0,
\qquad c_N=\frac{\mu_2}{N-1}=\frac2{N^2}.$$

The relabeled family, with the trivial laws at $N=0,1$, satisfies the
Möhle–Sagitov conditions. For fixed $n$, as $N\to\infty$, the ancestral
partitions in both encodings at $\lfloor tN^2/2\rfloor$ Moran steps,
$t\ge0$, converge in finite-dimensional distributions to Kingman's
$n$-coalescent started from singletons. With the explicit convention of
$N$ Moran steps per generation, the clock is $N/2$ generations, half the
neutral Wright–Fisher clock for the same number of gene copies.
Excluding self-replacement or introducing selection changes this model
and is not covered implicitly.

## Depends on

- [Cannings model of a haploid population](../../coalescent-theory/multiple-merger-coalescents/cannings-models/cannings-model.md)
- [Offspring numbers of a parent map](../../coalescent-theory/multiple-merger-coalescents/cannings-models/offspring.md)
- [Factorial moments of the offspring numbers](../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/factorial-moment.md)
- [Pair-coalescence probability of a Cannings model](../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/pair-coalescence.md)
- [Set partitions of a labeled sample](../../coalescent-theory/partition-valued-kingman-coalescent/sample-partition.md)
- [Möhle–Sagitov conditions for a Kingman genealogy limit](../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/mohle-sagitov.md)
- [Finite-dimensional distributions of Kingman's coalescent](../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/kingman-fdd.md)

## Proof depends on

- [Exchangeable offspring numbers](../../coalescent-theory/multiple-merger-coalescents/cannings-models/expect-offspring-comp-perm.md)
- [The probability that two distinct children share a parent](../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/expect-pair.md)
- [The probability of an event for a subsample](../../coalescent-theory/multiple-merger-coalescents/cannings-models/sample-prob-comp-emb.md)
- [One generation of the ancestral process](../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/step.md)
- [One-generation transition matrix of the ancestral partition](../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/ancestral-matrix.md)
- [Mergers of two blocks of a partition](../../coalescent-theory/partition-valued-kingman-coalescent/card-is-merge.md)
- [One-generation transition probability of the lineage count](../../coalescent-theory/multiple-merger-coalescents/cannings-models/lineage-prob.md)
- [Finite-dimensional distributions of a finite Markov chain](../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/chain-fdd.md)
- [Testing equality on finite time sets](../../../Probability/stochastic-processes/finite-dimensional-marginals-determine-the-proce/testing-equality-on-finite-time-sets.md)
- [Möhle–Sagitov: genealogies converge to Kingman's in finite dimensions](../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/tendsto-chain-fdd.md)
- [Wright–Fisher as a Cannings model with clock N generations](../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/wright-fisher-as-a-cannings-model-satisfying-moh.md)

## Background

- [Moran allele-count matrix, specialized to relative fitness one](moran-matrix.md)

## Expansion

- Conditional on any value of $f$ of positive probability, the law of
  $\widetilde f$ is invariant under precomposition by any child permutation
  and postcomposition by any parent permutation.
- In either encoding all offspring counts are one exactly when $R=J$.
  Otherwise one parent has two children, one has none and the rest have
  one each. Each specified parent has two children with probability
  $(N-1)/N^2$.
- In either encoding, conditional on any ancestral history of positive
  probability with $b$ current blocks, each specified unordered pair of
  blocks merges alone in the next step with probability $2/N^2$. The
  partition stays unchanged with probability $1-b(b-1)/N^2$. No other
  transition occurs.
- In both lineage-count chains, from $2\le b\le n$ lineages the next count
  is $b-1$ with probability $b(b-1)/N^2$ and $b$ otherwise. Counts zero
  and one are absorbing.

## Sources

- M. Möhle and S. Sagitov, "A classification of coalescent processes for haploid exchangeable population models", Annals of Probability 29 (2001), 1547–1562, <https://doi.org/10.1214/aop/1015345761>. The moments are computed above.
