# Path-level convergence of rescaled ancestral partition chains in Skorokhod space

For each population size $N$, let $W_N$ be a [Cannings model](../cannings-models/cannings-model.md).
For $N \ge 2$, write $c_N$ for the probability that two distinct children share a parent and
$\mu_{3,N}$ for the third factorial moment of a parent's offspring count. Assume the
[Möhle–Sagitov conditions](mohle-sagitov.md): $c_N>0$ eventually, $c_N \to 0$ and
$\mu_{3,N}/(N^2 c_N) \to 0$ as $N \to \infty$.

Fix $n \in \mathbb N$ and give the set $\mathcal P_n$ of partitions of $\{0,\ldots,n-1\}$ the
discrete metric. For $N \ge \max\{2,n\}$ with $c_N>0$, let $A^{(N)}_g$ be the ancestral partition of the
sample $g$ generations back, starting from singletons and using independent parent maps with law
$W_N$ in successive generations. Set

$$X^{(N)}_t = A^{(N)}_{\lfloor t/c_N\rfloor}, \qquad t\ge 0.$$

As $N \to \infty$, $X^{(N)}$ converges in law in $D([0,\infty),\mathcal P_n)$ with the local
Skorokhod $J_1$ topology to Kingman's $n$-coalescent, the continuous-time Markov chain started
from singletons in which each pair of blocks merges at rate $1$. For $n=0$ or $1$ both paths
are constant. Here $D$ denotes the space of right-continuous paths with left limits. Local
$J_1$ convergence of paths means $J_1$ convergence on $[0,T]$ for every $T>0$ at which the
limit path is continuous.

## Depends on

- [Cannings model](../cannings-models/cannings-model.md)
- [Pair-coalescence probability](pair-coalescence.md)
- [Offspring factorial moments](factorial-moment.md)
- [Möhle–Sagitov conditions](mohle-sagitov.md)
- [Partitions of a labelled sample](../../partition-valued-kingman-coalescent/sample-partition.md)
- [Law of an independent input path](../../../../Probability/markov-chains/foster-lyapunov-criteria/drift-and-hitting-bounds-for-iterated-random-map/path-measure.md)
- [Ancestral partition chain](../../../population-genetics/haldane-s-survival-probability-of-a-beneficial-m/serial-transfer-model-of-the-lenski-experiment/ancestral-chain.md)
- [Kingman's partition rate matrix](../../partition-valued-kingman-coalescent/partition-rate.md)
- [Law of the driving steps of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Continuous-time Markov chain path](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Skorokhod space of partition-valued paths on compact intervals](../../../population-genetics/haldane-s-survival-probability-of-a-beneficial-m/serial-transfer-model-of-the-lenski-experiment/skorokhod-partition-space.md)

## Proof depends on

- [One generation of the ancestral process](step.md)
- [One-generation transition matrix of the ancestral partition](ancestral-matrix.md)
- [Probability that two distinct children share a parent](expect-pair.md)
- [Under Möhle–Sagitov, transition matrices converge to Kingman's](tendsto-ancestral-matrix-pow.md)
- [Finite-dimensional convergence of the ancestral chain](tendsto-chain-fdd.md)
- [Kingman's partition rate matrix is a rate matrix](../../partition-valued-kingman-coalescent/is-rate-matrix-partition-rate.md)
- [Finite-dimensional distributions of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md)
- [Holding times and jump chain of Kingman's coalescent](../../partition-valued-kingman-coalescent/holding-times-and-jump-chain-of-kingman-s-n-coal.md)
- [Endpoint-aware modulus of finite-valued càdlàg paths](../../../../Probability/convergence-of-measures/skorokhod-space/endpoint-aware-modulus-w-t-of-finite-valued-cadl.md)
- [Sufficient criterion for tightness on the half-line](../../../../Probability/convergence-of-measures/skorokhod-space/sufficient-criterion-for-relative-compactness-an.md)
- [J1 tightness criterion for finite-state pure-jump processes (jump separation)](../../../../Probability/convergence-of-measures/skorokhod-space/j1-tightness-criterion-for-finite-state-pure-jum.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658> (Skorokhod convergence of jump processes).
- M. Möhle and S. Sagitov, A classification of coalescent processes for haploid exchangeable population models, *Ann. Probab.* 29 (2001), 1547–1562, <https://doi.org/10.1214/aop/1015345761> (limit).
