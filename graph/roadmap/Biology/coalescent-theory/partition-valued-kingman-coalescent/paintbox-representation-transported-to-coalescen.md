# The paintbox representation for the partitions of Kingman's coalescent

Let $(\Pi_t)_{t\ge 0}$ be Kingman's coalescent on $\mathbb N=\{1,2,\ldots\}$, started from the
partition into singletons. For each fixed real $t\ge 0$, $\Pi_t$ is exchangeable: its law is invariant
under every permutation of $\mathbb N$ that moves only finitely many labels.

For each positive integer $n$ write $[n]=\{1,\ldots,n\}$ and let $\Pi_t|_{[n]}$ denote the
restriction to these labels. Almost surely, every block $B$ of $\Pi_t$ has a frequency
$\lim_{n\to\infty}|B\cap[n]|/n$. Let $S_t$ list the positive frequencies in decreasing order,
with multiplicities and padded with zeros if the list is finite. The law of $\Pi_t$ is the mixture
of paintbox laws with mixing measure the law of $S_t$.

## Depends on

- [Kingman's coalescent on the natural numbers](kingman-coalescent-on-n-as-a-time-indexed-cadlag.md)
- [Pull-back of a finite partition along a map](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/comap.md)

## Proof depends on

- [Relabeling invariance of Kingman's n-coalescent](relabeling-invariance.md)
- [Exchangeability of the time-t marginal](time-law-comap-perm.md)
- [Consistency of the partition-valued coalescents](sum-time-law-restrict.md)
- [From the paintbox to the partitions of the coalescent](bridge-from-the-shared-paintbox-to-the-coalescen.md)
- [Kingman's paintbox representation of exchangeable random partitions](../../../Probability/foundations/exchangeable-random-partitions/kingman-paintbox-representation-of-exchangeable.md)

## Expansion

The remaining result is the transport of the conditional paintbox law to coherent families of
set partitions, with the following compatibility under restriction and permutation.

For each fixed $t\ge 0$ and almost every mass sequence $s$ under the law of $S_t$, conditional on
$S_t=s$ the family $(\Pi_t|_{[n]})_{n\ge 1}$ has the joint law of the restrictions of a single
paintbox partition with masses $s$. For integers $1\le m\le n$ and any injection $f:[m]\to[n]$,
the pull-back $f^*(\Pi_t|_{[n]})$ has the same conditional law as $\Pi_t|_{[m]}$. This includes
restriction to the first $m$ labels and, when $m=n$, every permutation of $[n]$.

## Sources

- J. F. C. Kingman, The representation of partition structures, *J. London Math. Soc.* (2) 18 (1978), 374–380 (partition structures).
- N. Berestycki, Recent progress in coalescent theory, *Ensaios Matemáticos* 16 (2009), <https://arxiv.org/abs/0909.3985> (exchangeable partitions).
