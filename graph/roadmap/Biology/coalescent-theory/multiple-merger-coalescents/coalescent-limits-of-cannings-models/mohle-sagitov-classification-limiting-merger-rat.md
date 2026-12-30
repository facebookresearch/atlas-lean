# Möhle–Sagitov classification of the coalescent limits of Cannings models

Consider [Cannings models](../cannings-models/cannings-model.md) of population size $N$, with
independent copies of the parent map in successive generations. Write $\nu_i$ for the
[number of offspring](../cannings-models/offspring.md) of parent $i$ and $c_N$ for the
[probability that two distinct sampled children share a parent](../cannings-models/coal-prob.md).

**Raw-moment hypothesis.** Assume $c_N>0$ for all sufficiently large $N$ and $c_N\to 0$.
For every integer $a\ge 1$ and tuple $k=(k_1,\ldots,k_a)$ of integers $k_i\ge 2$, put
$m=k_1+\cdots+k_a$. Assume that the following limit exists and is finite, where
$(x)_j=x(x-1)\cdots(x-j+1)$ is the falling factorial:

$$\phi_a(k)=\lim_{N\to\infty}\frac{\mathbb E\bigl[\prod_{i=1}^a (\nu_i)_{k_i}\bigr]}{N^{m-a}c_N}.$$

**From moments to rates.** For each integer $s\ge 0$, let $\pi$ be a specified partition of
$b=m+s$ labelled children into blocks of sizes $k_1,\ldots,k_a$ and $s$ singletons. Let
$P_N(\pi)$ be the [probability](../cannings-models/sample-prob.md) that the partition by common
parent is exactly $\pi$ in a sample of $b$ distinct children. Then the
[pattern limits](generator-convergence-of-cannings-partition-chai.md) exist:

$$\lim_{N\to\infty}\frac{P_N(\pi)}{c_N}=q(k;s).$$

The inclusion–exclusion transform from $\phi$ to these rates is

$$q(k;0)=\phi_a(k),\qquad
q(k;s+1)=q(k;s)-\sum_{i=1}^a q(k+e_i;s)-s\,q((k,2);s-1).$$

Here $k+e_i$ increases just $k_i$ by one, $(k,2)$ appends a part of size two, and the last term
is omitted when $s=0$. Each rate is for one labelled pattern, not a sum over patterns of the
same sizes. In particular, the raw moment need not give the rate with singletons present. In the
sweepstake model, all children share one uniformly chosen parent with probability $c_N$ and the
parent map is otherwise a uniform bijection. Then $\phi_1(2)=1$ but $q((2);1)=0$.

**Classification.** There is a unique finite Borel measure $\Xi$ on the ranked simplex
with its product topology,

$$\Delta=\{x=(x_1,x_2,\ldots):x_1\ge x_2\ge\cdots\ge 0,\ \sum_{i\ge 1}x_i\le 1\},$$

such that $q(k;s)$ equals the [Ξ-merger rate](../../coalescents/xi-coalescents-simultaneous-multiple-collisions.md)
$\lambda_{b;k_1,\ldots,k_a;s}$ for every $k$ and $s$. For every fixed sample size $n\ge 2$,
the ancestral partition chain started from singletons and observed at generations
$\lfloor t/c_N\rfloor$, $t\ge 0$, converges in finite-dimensional distributions to the
[Ξ-coalescent on that sample](../../coalescents/xi-coalescent-partition-valued-ctmc-and-restrict.md)
started from singletons.

The classification concerns the whole family of sample sizes. A positive $q(k;s)$ with
$a\ge 2$ gives simultaneous mergers. If all such rates vanish, the limit is a
[Λ-coalescent](../../coalescents/the-coalescent-rate-matrix-on-partitions-of-a-fi.md)
with $\Lambda$ the image of $\Xi$ under $x\mapsto x_1$. In this case the limit is
[Kingman's coalescent](../../partition-valued-kingman-coalescent/partition-rate.md) exactly when
the triple-merger rate $q((3);0)$ vanishes.

## Depends on

- [Cannings model of a haploid population](../cannings-models/cannings-model.md)
- [Offspring numbers of a parent map](../cannings-models/offspring.md)
- [Expectation under a Cannings model](../cannings-models/expect.md)
- [Coalescence probability of a Cannings model](../cannings-models/coal-prob.md)
- [Probability of an event for the parents of a sample](../cannings-models/sample-prob.md)
- [Set partitions of a labelled sample](../../partition-valued-kingman-coalescent/sample-partition.md)
- [One-generation transition matrix of the ancestral partition](../kingman-limit-of-cannings-models/ancestral-matrix.md)
- [Finite-dimensional distributions of a finite Markov chain](../kingman-limit-of-cannings-models/chain-fdd.md)
- [Merger rates of a coalescent with simultaneous multiple collisions](../../coalescents/xi-coalescents-simultaneous-multiple-collisions.md)
- [The Ξ-coalescent rate matrix on partitions of a finite sample](../../coalescents/xi-coalescent-partition-valued-ctmc-and-restrict.md)
- [The Λ-coalescent rate matrix on partitions of a finite sample](../../coalescents/the-coalescent-rate-matrix-on-partitions-of-a-fi.md)
- [Rate matrix of Kingman's partition-valued coalescent](../../partition-valued-kingman-coalescent/partition-rate.md)

## Proof depends on

- [One-generation sampling identity for Cannings partitions](../cannings-models/exact-one-generation-sampling-identity-for-canni.md)
- [The probability of an event for a subsample](../cannings-models/sample-prob-comp-emb.md)
- [The ratio of the k-th power to the k-th falling factorial tends to 1](../kingman-limit-of-cannings-models/tendsto-pow-div-desc-factorial.md)
- [Generator convergence of Cannings ancestral partition chains under pattern limits](generator-convergence-of-cannings-partition-chai.md)
- [Convergence of Cannings ancestral partition chains for a fixed sample size](mohle-sagitov-fixed-n-cannings-partition-generat.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)
- [Pitman's merger rate](../../coalescents/merger-rate.md)
- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)

## Expansion

The moment problem on $\Delta$ has two parts:

1. Existence of a finite measure $\Xi$ with $\lambda_{m;k_1,\ldots,k_a;0}=\phi_a(k)$ for every tuple in the raw-moment hypothesis.
2. Uniqueness of a finite measure on $\Delta$ given its rates with no singletons, across all sample sizes.

## Sources

- M. Möhle and S. Sagitov, A classification of coalescent processes for haploid exchangeable population models, *Ann. Probab.* 29 (2001), 1547–1562, <https://doi.org/10.1214/aop/1015345761> (classification theorem).
- J. Schweinsberg, Coalescents with simultaneous multiple collisions, *Electron. J. Probab.* 5 (2000), paper 12, <https://doi.org/10.1214/EJP.v5-68> (Ξ rates).
